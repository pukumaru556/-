# app.py
# -*- coding: utf-8 -*-
"""
Dukascopy ティック値幅ランキング（Streamlit Webアプリ）
- ブラウザで動作／リンク共有OK
- 機能：USDJPYなどのティックを取得→「1ティック差」ランキング
- 期間：最大365日（デフォルト30日）／ランキング最大5000位（デフォルト50位）
- フィルタ：時間、5分帯（00-04/05-09/…/55-59）、曜日、上下、表示用の値幅上限
- 表示時刻：東京時間（JST）
- 異常除外：ギャップ>60秒で比較リセット、ask<bidや極端スプレッド除外、
             1ティック差の上限（JPY系>=0.20、非JPY>=0.01）で除外
- 出力：表表示、PDFダウンロード、CSVダウンロード、異常ログCSVダウンロード
- キャッシュ：cache_bi5/ に保存し再利用（ダウンロード済みを再利用）
"""

import sys, os, importlib, datetime, math, heapq, lzma, struct, io, csv, time

# ===== 必要ライブラリを（足りなければ）自動インストール =====
NEEDED = ["streamlit", "requests", "numpy", "pandas", "matplotlib"]
for lib in NEEDED:
    try:
        importlib.import_module(lib)
    except ImportError:
        import subprocess
        subprocess.run([sys.executable, "-m", "pip", "install", lib], check=True)

import streamlit as st
import requests, numpy as np, pandas as pd, matplotlib
import matplotlib.pyplot as plt
from matplotlib import rcParams, font_manager
from matplotlib.backends.backend_pdf import PdfPages

# ===== 日本語フォント設定（PDF文字化け対策）=====
def 設定_日本語フォント():
    候補 = ["Yu Gothic", "Meiryo", "MS Gothic", "Noto Sans CJK JP"]
    rcParams["pdf.fonttype"] = 42  # TrueType埋め込み
    rcParams["ps.fonttype"] = 42
    rcParams["axes.unicode_minus"] = False
    for name in 候補:
        try:
            font_manager.findfont(name, fallback_to_default=False)
            rcParams["font.family"] = name
            return name
        except Exception:
            continue
    # 見つからない場合は既定フォント（日本語は置換される可能性あり）
    return None

# ===== ルート/ログ/設定 =====
BASE_DIR = os.path.dirname(os.path.abspath(__file__))
CACHE_ROOT = os.path.join(BASE_DIR, "cache_bi5")
os.makedirs(CACHE_ROOT, exist_ok=True)

GAP_SEC_RESET = 60                  # 60秒超の空白で比較リセット
MAX_TICK_JUMP_JPY = 0.20            # JPY系：1ティック 0.20 以上は除外
MAX_TICK_JUMP_NONJPY = 0.01         # 非JPY：1ティック 0.01 以上は除外
MAX_SPREAD_JPY = 0.50               # スプレッド上限（円）
MAX_SPREAD_NONJPY = 0.05            # スプレッド上限

# ===== 便利関数 =====
def 最近の平日に直す(d: datetime.date) -> datetime.date:
    if d.weekday() == 5:  # 土
        return d - datetime.timedelta(days=1)
    if d.weekday() == 6:  # 日
        return d + datetime.timedelta(days=1)
    return d

def 価格スケール(pair: str) -> int:
    p = pair.upper().replace("/", "")
    return 1000 if "JPY" in p else 100000

def キャッシュパス(pair: str, year: int, month_idx0: int, day: int, hour: int) -> str:
    path = os.path.join(CACHE_ROOT, pair, str(year), f"{month_idx0:02d}", f"{day:02d}")
    os.makedirs(path, exist_ok=True)
    return os.path.join(path, f"{hour:02d}h_ticks.bi5")

@st.cache_data(show_spinner=False, ttl=86400, max_entries=50000)
def 時間ファイルを取得(pair: str, year: int, month_idx0: int, day: int, hour: int) -> bytes:
    cpath = キャッシュパス(pair, year, month_idx0, day, hour)
    empty_marker = cpath + ".empty"
    # キャッシュ利用
    if os.path.exists(empty_marker):
        return b""
    if os.path.exists(cpath):
        try:
            with open(cpath, "rb") as f:
                content = f.read()
            return lzma.decompress(content)
        except Exception:
            try: os.remove(cpath)
            except Exception: pass
    # ネット取得
    base = "https://datafeed.dukascopy.com/datafeed"
    url = f"{base}/{pair}/{year}/{month_idx0:02d}/{day:02d}/{hour:02d}h_ticks.bi5"
    headers = {"User-Agent": "Mozilla/5.0 TickAnalyzer/webapp"}
    for attempt in range(3):
        try:
            r = requests.get(url, headers=headers, timeout=20)
            if r.status_code == 200:
                content = r.content
                # キャッシュ保存
                try:
                    with open(cpath, "wb") as f: f.write(content)
                except Exception:
                    pass
                try:
                    return lzma.decompress(content)
                except lzma.LZMAError:
                    try: open(empty_marker, "wb").close()
                    except Exception: pass
                    return b""
            elif r.status_code in (403, 404):
                try: open(empty_marker, "wb").close()
                except Exception: pass
                return b""
        except Exception:
            pass
        time.sleep(0.4 * (2 ** attempt))
    return b""

def 曜日JP(dt: datetime.datetime) -> str:
    return ["月", "火", "水", "木", "金", "土", "日"][dt.weekday()]

def 価格を整える(a: float, b: float):
    # (ask,bid) の順に整える（順序ブレ対策）
    ask = a if a >= b else b
    bid = b if a >= b else a
    return ask, bid

def 妥当スプレッドか(ask: float, bid: float, is_jpy: bool) -> bool:
    if ask <= bid: return False
    sp = ask - bid
    return sp <= (MAX_SPREAD_JPY if is_jpy else MAX_SPREAD_NONJPY)

# ===== 中核：データ分析（時系列順＋厳格フィルタ）=====
def データ分析(pair: str, start_date: datetime.date, end_date: datetime.date, 上位N: int):
    """
    start_date～end_date をUTC時系列（古→新）で走査し、
    直前ティックからの差（=1ティック差）の絶対値が大きい順に上位N件を返す。
    """
    scale = 価格スケール(pair)
    is_jpy = (scale == 1000)
    上限 = MAX_TICK_JUMP_JPY if is_jpy else MAX_TICK_JUMP_NONJPY

    最小ヒープ = []  # (値幅, UTC時刻, 方向)
    前ミッド = None
    前時刻 = None
    異常ログ = []   # ダウンロード用に返す

    d = start_date
    while d <= end_date:
        if d.weekday() >= 5:  # 土日スキップ
            d += datetime.timedelta(days=1); continue
        y, m0, dd = d.year, d.month - 1, d.day
        for hour in range(24):  # 0→23
            raw = 時間ファイルを取得(pair, y, m0, dd, hour)
            if not raw: continue
            try:
                recs = struct.iter_unpack('>3I2f', raw)  # [ms, v2, v3, askVol, bidVol]
            except struct.error:
                continue
            base_utc = datetime.datetime(y, d.month, dd, hour, 0, 0, tzinfo=datetime.timezone.utc)
            for ms, v2, v3, _av, _bv in recs:
                p2 = v2 / scale; p3 = v3 / scale
                ask, bid = 価格を整える(p3, p2)
                t_utc = base_utc + datetime.timedelta(milliseconds=ms)
                t_jst = t_utc.astimezone(datetime.timezone(datetime.timedelta(hours=9)))

                # スプレッド健全性
                if not 妥当スプレッドか(ask, bid, is_jpy):
                    異常ログ.append(("bad_spread_or_ask<bid", t_jst, ask, bid, None))
                    前ミッド = None; 前時刻 = None
                    continue

                mid = (ask + bid) / 2.0

                # 逆行/ギャップで比較リセット
                if 前時刻 is not None:
                    if t_utc <= 前時刻:
                        前ミッド = None; 前時刻 = None
                    else:
                        gap = (t_utc - 前時刻).total_seconds()
                        if gap > GAP_SEC_RESET:
                            前ミッド = None; 前時刻 = None

                # 差分
                if 前ミッド is not None:
                    diff = abs(mid - 前ミッド)
                    if diff > 上限:
                        異常ログ.append(("excessive_single_tick_jump", t_jst, ask, bid, diff))
                    else:
                        direction = "上" if (mid - 前ミッド) > 0 else "下"
                        if len(最小ヒープ) < 上位N:
                            heapq.heappush(最小ヒープ, (diff, t_utc, direction))
                        else:
                            if diff > 最小ヒープ[0][0]:
                                heapq.heapreplace(最小ヒープ, (diff, t_utc, direction))

                前ミッド = mid
                前時刻 = t_utc
        d += datetime.timedelta(days=1)

    上位 = sorted(最小ヒープ, key=lambda x: x[0], reverse=True)

    結果 = []
    小数桁 = 3 if is_jpy else 5
    for rank, (diff, t_utc, direction) in enumerate(上位, start=1):
        t_jst = t_utc.astimezone(datetime.timezone(datetime.timedelta(hours=9)))
        結果.append({
            "順位": rank,
            "東京時間": t_jst.strftime("%Y-%m-%d %H:%M:%S"),
            "曜日": 曜日JP(t_jst),
            "値幅": f"{diff:.{小数桁}f}",
            "方向": direction,
            "備考": ""  # 後で簡易偏りを付与
        })

    # 簡易偏り（横並び " / "）
    if 結果:
        時間C, 曜日C = {}, {}
        for row in 結果:
            dt = datetime.datetime.strptime(row["東京時間"], "%Y-%m-%d %H:%M:%S")
            時間C[dt.hour] = 時間C.get(dt.hour, 0) + 1
            曜日C[row["曜日"]] = 曜日C.get(row["曜日"], 0) + 1
        よく出る時間 = {h for h, c in 時間C.items() if c >= 3}
        よく出る曜日 = set()
        if 曜日C:
            多い曜 = max(曜日C, key=曜日C.get)
            if 曜日C[多い曜] >= math.ceil(0.3 * len(結果)):
                よく出る曜日 = {多い曜}
        for row in 結果:
            dt = datetime.datetime.strptime(row["東京時間"], "%Y-%m-%d %H:%M:%S")
            note = []
            if dt.hour in よく出る時間: note.append(f"よく起きる時間 {dt.hour:02d}:00")
            if row["曜日"] in よく出る曜日: note.append(f"よく起きる曜日 {row['曜日']}")
            row["備考"] = " / ".join(note)

    # 異常ログをDataFrame化
    if 異常ログ:
        al = []
        for reason, t_jst, ask, bid, diff in 異常ログ:
            al.append({
                "東京時間": t_jst.strftime("%Y-%m-%d %H:%M:%S"),
                "理由": reason,
                "ask": ask, "bid": bid, "差分": diff
            })
        anom_df = pd.DataFrame(al)
    else:
        anom_df = pd.DataFrame(columns=["東京時間","理由","ask","bid","差分"])

    return pd.DataFrame(結果), anom_df

# ===== PDF 生成（備考横並び・ワイド）=====
def dfをPDFバイト(df: pd.DataFrame) -> bytes:
    設定_日本語フォント()
    if "備考" in df.columns:
        df = df.copy()
        df["備考"] = df["備考"].apply(lambda s: s.replace("\n", " ").strip() if isinstance(s, str) else "")

    rows = df.values.tolist()
    cols = df.columns.tolist()

    colWidths = [0.05, 0.19, 0.06, 0.08, 0.06, 0.56]  # 備考ワイド＆横並び
    font_size = 8.0
    rows_per_page = 42

    buf = io.BytesIO()
    with PdfPages(buf) as pdf:
        total = len(rows)
        if total == 0:
            fig = plt.figure(figsize=(11, 8.5))
            plt.axis('off')
            plt.text(0.5, 0.5, "データがありません", ha='center', va='center', fontsize=12)
            pdf.savefig(fig, bbox_inches='tight'); plt.close(fig)
        else:
            for start in range(0, total, rows_per_page):
                end = min(start + rows_per_page, total)
                page_rows = rows[start:end]
                fig = plt.figure(figsize=(11, 8.5))
                ax = plt.gca(); ax.axis('off')
                table = plt.table(cellText=page_rows, colLabels=cols, cellLoc='center',
                                  loc='center', colWidths=colWidths)
                table.auto_set_font_size(False); table.set_fontsize(font_size)
                cells = table.get_celld(); notes_col = len(cols) - 1
                for (r, c), cell in cells.items():
                    if r == 0:
                        cell.set_text_props(fontweight='bold')
                        if c == notes_col: cell.get_text().set_ha('left')
                    elif c == notes_col:
                        cell.get_text().set_ha('left')
                pdf.savefig(fig, bbox_inches='tight'); plt.close(fig)
    return buf.getvalue()

# ===== Streamlit UI =====
st.set_page_config(page_title="ティック値幅ランキング（Web）", layout="wide")
st.title("ティック値幅ランキング（Dukascopy / Web共有版）")

with st.sidebar:
    st.header("入力（まずはここ）")
    pair = st.text_input("通貨ペア（例：USDJPY）", value="USDJPY").upper().replace("/", "")
    基準日 = st.date_input("基準日（最も近い営業日に補正）", value=datetime.date.today())
    日数 = st.number_input("日数（1～365、デフォルト30）", min_value=1, max_value=365, value=30, step=1)
    上位N = st.number_input("ランキング数（1～5000、デフォルト50）", min_value=1, max_value=5000, value=50, step=10)

    st.markdown("---")
    st.header("フィルタ（表示用）")
    hour = st.selectbox("時間（JST）", ["すべて"] + [f"{h:02d}" for h in range(24)], index=0)
    min5 = st.selectbox("5分帯", ["すべて"] + [f"{m:02d}-{min(m+4,59):02d}" for m in range(0,60,5)], index=0)
    dow = st.selectbox("曜日", ["すべて","月","火","水","木","金","土","日"], index=0)
    direction = st.selectbox("上下方向", ["すべて","上","下"], index=0)
    cap_str = st.text_input("値幅上限（表示。例 0.05）", value="")

    run = st.button("分析する", type="primary")

# 入力の補正
基準日 = 最近の平日に直す(基準日)

# セッションに保存
if "all_df" not in st.session_state:
    st.session_state.all_df = None
    st.session_state.anom_df = None

# 実行
if run:
    with st.spinner("データ取得＆分析中…（期間が長いと時間がかかります）"):
        start_date = 基準日 - datetime.timedelta(days=int(日数)-1)
        end_date = 基準日
        try:
            df, anom = データ分析(pair, start_date, end_date, int(上位N))
            st.session_state.all_df = df
            st.session_state.anom_df = anom
        except Exception as e:
            st.error(f"エラーが発生しました：{e}")
            st.stop()

# 表示領域
all_df = st.session_state.all_df
anom_df = st.session_state.anom_df

def 適用フィルタ(df: pd.DataFrame) -> pd.DataFrame:
    if df is None or df.empty: return df
    out = df.copy()
    # 時間
    if hour != "すべて":
        out = out[out["東京時間"].str[11:13] == hour]
    # 5分帯
    if min5 != "すべて":
        m_start = int(min5.split("-")[0])
        mask = out["東京時間"].str[14:16].astype(int).floordiv(5).mul(5).eq(m_start)
        out = out[mask]
    # 曜日
    if dow != "すべて":
        out = out[out["曜日"] == dow]
    # 上下
    if direction != "すべて":
        out = out[out["方向"] == direction]
    # 値幅上限（表示）
    if cap_str.strip():
        try:
            cap = float(cap_str.strip())
            out = out[pd.to_numeric(out["値幅"], errors="coerce") <= cap]
        except ValueError:
            pass
    return out

st.markdown("### ランキング結果（JST）")
if all_df is None:
    st.info("左のサイドバーで入力し、「分析する」を押してください。")
else:
    show_df = 適用フィルタ(all_df)

    # 件数表示
    col_a, col_b = st.columns([1,3])
    with col_a:
        st.metric("件数", f"{len(show_df):,} / {len(all_df):,}")
    with col_b:
        st.caption("※ 表示件数はフィルタ後。PDF/CSVは「表示中の結果」を出力します。")

    # 表
    st.dataframe(show_df, use_container_width=True, height=520)

    # ダウンロード（PDF / CSV / 異常ログCSV）
    c1, c2, c3 = st.columns(3)
    with c1:
        pdf_bytes = dfをPDFバイト(show_df)
        st.download_button(
            "PDFダウンロード（表示中）",
            data=pdf_bytes,
            file_name="TickRangeRanking.pdf",
            mime="application/pdf"
        )
    with c2:
        csv_buf = io.StringIO()
        show_df.to_csv(csv_buf, index=False, encoding="utf-8-sig")
        st.download_button(
            "CSVダウンロード（表示中）",
            data=csv_buf.getvalue().encode("utf-8-sig"),
            file_name="TickRangeRanking.csv",
            mime="text/csv"
        )
    with c3:
        if anom_df is not None and not anom_df.empty:
            anom_buf = io.StringIO()
            anom_df.to_csv(anom_buf, index=False, encoding="utf-8-sig")
            st.download_button(
                "異常ログCSV（内部除外の記録）",
                data=anom_buf.getvalue().encode("utf-8-sig"),
                file_name="anomalies.csv",
                mime="text/csv"
            )
        else:
            st.button("異常ログなし", disabled=True)

st.markdown("---")
with st.expander("ヘルプ（用語・注意点）", expanded=False):
    st.markdown(
        """
- **値幅（1ティック差）**：直前ティックのミッド価格（(ask+bid)/2）との差の**絶対値**。  
- **時間/5分帯/曜日/上下**：表示用の絞り込みです（**JST**）。  
- **内部の異常除外**：  
  - 連続性が **60秒超の空白**で切れたら比較を**リセット**  
  - **ask ≤ bid** や **極端なスプレッド**（JPY>0.50 / 非JPY>0.05）は除外  
  - **1ティック差の上限**：**JPY系 0.20 / 非JPY 0.01** を超えた単発ジャンプは除外  
- **キャッシュ**：`cache_bi5/` に保存し、同じ時間帯は再ダウンロードしません。  
- **PDFの日本語**：サーバーに日本語フォントが無い場合、英数字フォントに置換されます。  
        """
    )
