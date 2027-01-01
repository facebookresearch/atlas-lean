"""Adversarial & raw-byte parity tests for opt-in AutoformBot subcomputation caching."""

from __future__ import annotations

import concurrent.futures
import contextlib
import io
import json
import os
import sqlite3
import subprocess
import sys
import time
from pathlib import Path

from autoform_cli import _check_cache
from autoform_cli.__main__ import main as autoform_main
from autoform_cli.graph import load_graph
from autoform_cli.ui.render import publication_issues
from tests.ui.test_page_pool import _vault

AUTOFORM_ROOT = Path(__file__).resolve().parents[1]
PY = sys.executable


def _make_project(tmp_path: Path) -> Path:
    proj = tmp_path / "proj"
    (proj / "library" / "MathlibExt").mkdir(parents=True)
    (proj / "library" / "MathlibExt" / "Demo.lean").write_text(
        "namespace MathlibExt\n\ntheorem alpha : True := trivial\n\ntheorem beta : True := trivial\n\nend MathlibExt\n",
        encoding="utf-8",
    )
    (proj / "lean-toolchain").write_text("leanprover/lean4:v4.36.0\n", encoding="utf-8")
    (proj / "lakefile.toml").write_text('name = "demo"\n', encoding="utf-8")
    (proj / "lake-manifest.json").write_text('{"version": 7, "name": "demo", "packages": []}\n', encoding="utf-8")
    (proj / "graph" / "roadmap" / "Algebra").mkdir(parents=True)
    (proj / "graph" / "README.md").write_text("# Demo\n\n- [Roadmap](roadmap/README.md)\n", encoding="utf-8")
    (proj / "graph" / "roadmap" / "README.md").write_text("# Roadmap\n\n- [Algebra](Algebra/README.md)\n", encoding="utf-8")
    (proj / "graph" / "roadmap" / "Algebra" / "README.md").write_text(
        "# Algebra\n\n- [Alpha](alpha.md)\n- [Beta](beta.md)\n", encoding="utf-8"
    )
    (proj / "graph" / "roadmap" / "Algebra" / "alpha.md").write_text(
        "# Alpha\n\n## Statement\n\nAlpha holds.\n", encoding="utf-8"
    )
    (proj / "graph" / "roadmap" / "Algebra" / "beta.md").write_text(
        "# Beta\n\n## Statement\n\nBeta uses [Alpha](alpha.md).\n\n## Depends on\n\n- [Alpha](alpha.md)\n",
        encoding="utf-8",
    )
    (proj / "graph" / "links").mkdir(parents=True)
    (proj / "graph" / "links" / "_defaults.json").write_text(
        json.dumps({"object": {"type": "lean", "uri": "../.."}}) + "\n", encoding="utf-8"
    )
    for af_id, page, decl in (
        ("af_010000000000000000000001", "README.md", None),
        ("af_020000000000000000000002", "Algebra/README.md", None),
        ("af_0a000000000000000000000a", "Algebra/alpha.md", "MathlibExt.alpha"),
        ("af_0b000000000000000000000b", "Algebra/beta.md", "MathlibExt.beta"),
    ):
        row: dict[str, object] = {"id": af_id, "subject": [{"type": "generic", "uri": f"../../roadmap/{page}"}]}
        if decl is not None:
            row["object"] = [{"location": {"declaration": decl}}]
        shard = af_id[3:5]
        (proj / "graph" / "links" / shard).mkdir(parents=True, exist_ok=True)
        (proj / "graph" / "links" / shard / f"{af_id}.json").write_text(
            json.dumps(row, sort_keys=True) + "\n", encoding="utf-8"
        )
    return proj


def _run_check(
    proj: Path,
    *,
    cache_dir: Path | None = None,
    extra_args: tuple[str, ...] = (),
    extra_env: dict[str, str] | None = None,
    safe_path: bool = True,
) -> subprocess.CompletedProcess[bytes]:
    env = os.environ.copy()
    env.pop(_check_cache.ENV_ENABLE, None)
    env.pop(_check_cache.ENV_DIR, None)
    env["PYTHONPATH"] = str(AUTOFORM_ROOT)
    if cache_dir is not None:
        env[_check_cache.ENV_ENABLE] = "1"
        env[_check_cache.ENV_DIR] = str(cache_dir)
    if extra_env:
        env.update(extra_env)
    cmd = [PY, *(["-P"] if safe_path else []), "-m", "autoform_cli", "check", "graph", "--lean-root", ".", *extra_args]
    return subprocess.run(
        cmd,
        cwd=str(proj),
        env=env,
        capture_output=True,
        text=False,
        check=False,
    )


def test_off_by_default_works_without_sqlite3_and_matches_cold_and_warm_bytes(tmp_path: Path) -> None:
    proj = _make_project(tmp_path)
    cache_dir = tmp_path / "cache"

    # OFF writes nothing and works even when optional _sqlite3 is unavailable.
    off_raw = _run_check(proj, cache_dir=None)
    assert off_raw.returncode == 0, off_raw.stdout + off_raw.stderr
    assert not cache_dir.exists()

    no_sqlite_snip = (
        "import sys; sys.modules['_sqlite3'] = None; sys.modules['sqlite3'] = None; "
        "from autoform_cli.__main__ import main; "
        "raise SystemExit(main(['check', 'graph', '--lean-root', '.']))"
    )
    env_off = os.environ.copy()
    env_off.pop(_check_cache.ENV_ENABLE, None)
    env_off.pop(_check_cache.ENV_DIR, None)
    env_off["PYTHONPATH"] = str(AUTOFORM_ROOT)
    r_nosql_off = subprocess.run([PY, "-c", no_sqlite_snip], cwd=str(proj), env=env_off, capture_output=True, check=False)
    assert (r_nosql_off.returncode, r_nosql_off.stdout, r_nosql_off.stderr) == (
        off_raw.returncode,
        off_raw.stdout,
        off_raw.stderr,
    )

    # Even with cache ON, missing _sqlite3 falls back cleanly with identical bytes!
    env_on = env_off.copy()
    env_on[_check_cache.ENV_ENABLE] = "1"
    env_on[_check_cache.ENV_DIR] = str(tmp_path / "nosql_cache")
    r_nosql_on = subprocess.run([PY, "-c", no_sqlite_snip], cwd=str(proj), env=env_on, capture_output=True, check=False)
    assert (r_nosql_on.returncode, r_nosql_on.stdout, r_nosql_on.stderr) == (
        off_raw.returncode,
        off_raw.stdout,
        off_raw.stderr,
    )

    # Cold and warm ON match fresh live OFF byte-for-byte.
    cold = _run_check(proj, cache_dir=cache_dir)
    warm = _run_check(proj, cache_dir=cache_dir)
    assert (cache_dir / _check_cache.DB_FILENAME).is_file()
    assert (cold.returncode, cold.stdout, cold.stderr) == (off_raw.returncode, off_raw.stdout, off_raw.stderr)
    assert (warm.returncode, warm.stdout, warm.stderr) == (off_raw.returncode, off_raw.stdout, off_raw.stderr)


def test_recursion_headroom_site_reading_and_chapter_stretches_match_live(tmp_path: Path, monkeypatch) -> None:
    """Req (a): same-process site-reading at 1000->156->1000 and real chapter at limits 148..174 match live identically."""
    # Ensure in-process sys.path obeys the safe-path contract (no "" entry) so the cache actually activates!
    monkeypatch.setattr(sys, "path", [p for p in sys.path if p])
    # 1. Site reading limit 1000 -> 156 -> 1000 in one process with a shared warm cache.
    g = tmp_path / "site_proj" / "graph"
    (g / "roadmap").mkdir(parents=True)
    (g / "README.md").write_text("# Test\n", encoding="utf-8")
    (g / "roadmap" / "README.md").write_text("# Roadmap\n\n- [Page](page.md)\n", encoding="utf-8")
    (g / "roadmap" / "page.md").write_text(
        "# Page\n\n" + "".join("    " * d + "- level\n" for d in range(55)) + "\n[Back](README.md)\n",
        encoding="utf-8",
    )
    cache_dir = tmp_path / "headroom_cache"
    orig_limit = sys.getrecursionlimit()
    try:
        live_outputs: list[tuple[int, str, str]] = []
        cached_outputs: list[tuple[int, str, str]] = []
        for mode, out_list in (("off", live_outputs), ("on", cached_outputs)):
            if mode == "off":
                monkeypatch.delenv(_check_cache.ENV_ENABLE, raising=False)
                monkeypatch.delenv(_check_cache.ENV_DIR, raising=False)
            else:
                monkeypatch.setenv(_check_cache.ENV_ENABLE, "1")
                monkeypatch.setenv(_check_cache.ENV_DIR, str(cache_dir))
            for lim in (1000, 156, 1000):
                sys.setrecursionlimit(lim)
                so, se = io.StringIO(), io.StringIO()
                with contextlib.redirect_stdout(so), contextlib.redirect_stderr(se):
                    rc = autoform_main(["check", str(g), "--no-site-warnings"])
                out_list.append((rc, so.getvalue(), se.getvalue()))
        assert cached_outputs == live_outputs
        assert "maximum recursion depth exceeded" in cached_outputs[1][1]
        assert "maximum recursion depth exceeded" not in cached_outputs[0][1]
        assert "maximum recursion depth exceeded" not in cached_outputs[2][1]

        # 2. Real chapter with 2 leaves & 35 nested list levels across limits 148..174:
        # OFF vs cold ON vs warm ON must produce identical warnings at every single limit!
        book = _vault(tmp_path / "book", chapters=1, leaves=2, drafts=False)
        chap = book / "roadmap" / "chapter-0" / "README.md"
        chap.write_text(chap.read_text(encoding="utf-8") + "\n" + "".join("    " * d + "- layer\n" for d in range(35)), encoding="utf-8")
        sys.setrecursionlimit(orig_limit)
        model = load_graph(book)
        chap_cache = tmp_path / "chap_cache"
        for lim in range(148, 175):
            sys.setrecursionlimit(lim)
            monkeypatch.delenv(_check_cache.ENV_ENABLE, raising=False)
            off_issues = publication_issues(model, book, pool=False)
            monkeypatch.setenv(_check_cache.ENV_ENABLE, "1")
            monkeypatch.setenv(_check_cache.ENV_DIR, str(chap_cache))
            cold_issues = publication_issues(model, book, pool=False)
            warm_issues = publication_issues(model, book, pool=False)
            assert cold_issues == off_issues, f"cold mismatch at limit {lim}"
            assert warm_issues == off_issues, f"warm mismatch at limit {lim}"
    finally:
        sys.setrecursionlimit(orig_limit)


def test_entity_mutations_ignored_lean_cycles_and_unpublished_folders(tmp_path: Path) -> None:
    proj = _make_project(tmp_path)
    cache_dir = tmp_path / "cache"
    assert _run_check(proj, cache_dir=cache_dir).returncode == 0

    def assert_parity() -> subprocess.CompletedProcess[bytes]:
        live = _run_check(proj, cache_dir=None)
        warm = _run_check(proj, cache_dir=cache_dir)
        assert (warm.returncode, warm.stdout, warm.stderr) == (live.returncode, live.stdout, live.stderr)
        return live

    # 1. Duplicate Lean inside .pytest_cache/v/cache/ (must be seen immediately by live walk -> rc 1!).
    dup = proj / ".pytest_cache" / "v" / "cache" / "Another.lean"
    dup.parent.mkdir(parents=True)
    dup.write_text((proj / "library" / "MathlibExt" / "Demo.lean").read_text(encoding="utf-8"), encoding="utf-8")
    assert assert_parity().returncode == 1
    dup.unlink()
    assert assert_parity().returncode == 0

    # 2. Dependency cycle across pages (alpha -> beta -> alpha) caught identically on warm cache.
    alpha = proj / "graph" / "roadmap" / "Algebra" / "alpha.md"
    orig_alpha = alpha.read_text(encoding="utf-8")
    alpha.write_text(orig_alpha + "\n## Depends on\n\n- [Beta](beta.md)\n", encoding="utf-8")
    assert assert_parity().returncode == 1
    alpha.write_text(orig_alpha, encoding="utf-8")

    # 3. Case-only rename caught identically on warm cache.
    alpha.rename(proj / "graph" / "roadmap" / "Algebra" / "Alpha.md")
    assert assert_parity().returncode == 1
    (proj / "graph" / "roadmap" / "Algebra" / "Alpha.md").rename(alpha)

    # 4. Unpublished folder triggers full site_read population identically on warm cache (roadmap link into it -> rc 1).
    alg_readme = proj / "graph" / "roadmap" / "Algebra" / "README.md"
    orig_alg = alg_readme.read_text(encoding="utf-8")
    alg_readme.write_text("---\npublished: false\n---\n\n" + orig_alg, encoding="utf-8")
    assert assert_parity().returncode == 1
    alg_readme.write_text(orig_alg, encoding="utf-8")

    # 5. Editing Lean source to drop a credited declaration invalidates lean_scan immediately.
    demo = proj / "library" / "MathlibExt" / "Demo.lean"
    orig_demo = demo.read_text(encoding="utf-8")
    demo.write_text("namespace MathlibExt\n\ntheorem alpha : True := trivial\n\nend MathlibExt\n", encoding="utf-8")
    assert assert_parity().returncode == 1
    demo.write_text(orig_demo, encoding="utf-8")
    assert assert_parity().returncode == 0


def test_env_key_covers_external_graph_subdir_package_data_symlinks_and_term_columns(tmp_path: Path, monkeypatch) -> None:
    proj = _make_project(tmp_path)
    ext = tmp_path / "ext"
    (ext / "example" / "graph").mkdir(parents=True)
    (ext / "example" / "__init__.py").write_text("", encoding="utf-8")
    (ext / "example" / "graph" / "__init__.py").write_text("ACTIVE = True\n", encoding="utf-8")
    (ext / "example" / "data.txt").write_text("v1\n", encoding="utf-8")
    target_pkg = tmp_path / "sym_target"
    target_pkg.mkdir()
    (target_pkg / "__init__.py").write_text("VAL = 1\n", encoding="utf-8")
    os.symlink(target_pkg, ext / "sympkg")

    base_env = os.environ.copy()
    base_env["PYTHONPATH"] = f"{ext}{os.pathsep}{AUTOFORM_ROOT}"
    base_env["TERM"] = "xterm"
    base_env["COLUMNS"] = "80"

    # Unhashed "" (CWD) on sys.path MUST disable the cache immediately (single fail-closed rule).
    clean_path = [p for p in sys.path if p]
    monkeypatch.setattr(sys, "path", ["", *clean_path])
    assert _check_cache.compute_env_key(proj, env=base_env) is None
    # Unhashed repo_root on PYTHONPATH MUST also disable the cache immediately.
    monkeypatch.setattr(sys, "path", clean_path)
    env_repo = base_env.copy()
    env_repo["PYTHONPATH"] = f"{proj}{os.pathsep}{AUTOFORM_ROOT}"
    assert _check_cache.compute_env_key(proj, env=env_repo) is None

    k0 = _check_cache.compute_env_key(proj, env=base_env)
    assert k0 is not None

    # External package inside a directory named `graph/` is NOT skipped!
    (ext / "example" / "graph" / "__init__.py").write_text("ACTIVE = False\n", encoding="utf-8")
    k_graph = _check_cache.compute_env_key(proj, env=base_env)
    assert k_graph != k0
    (ext / "example" / "graph" / "__init__.py").write_text("ACTIVE = True\n", encoding="utf-8")

    # Non-.py package data file (.txt) change invalidates env_key!
    (ext / "example" / "data.txt").write_text("v2\n", encoding="utf-8")
    assert _check_cache.compute_env_key(proj, env=base_env) != k0
    (ext / "example" / "data.txt").write_text("v1\n", encoding="utf-8")

    # Symlinked external package target change invalidates env_key!
    (target_pkg / "__init__.py").write_text("VAL = 2\n", encoding="utf-8")
    assert _check_cache.compute_env_key(proj, env=base_env) != k0
    (target_pkg / "__init__.py").write_text("VAL = 1\n", encoding="utf-8")

    # TERM and COLUMNS changes invalidate env_key!
    env_term = base_env.copy()
    env_term["TERM"] = "dumb"
    assert _check_cache.compute_env_key(proj, env=env_term) != k0
    env_cols = base_env.copy()
    env_cols["COLUMNS"] = "120"
    assert _check_cache.compute_env_key(proj, env=env_cols) != k0

    # Toolchain bump invalidates env_key!
    (proj / "lean-toolchain").write_text("leanprover/lean4:v4.37.0\n", encoding="utf-8")
    assert _check_cache.compute_env_key(proj, env=base_env) != k0


def test_corruption_non_ascii_readonly_symlink_true_lru_eviction_and_concurrency(tmp_path: Path) -> None:
    proj = _make_project(tmp_path)
    live = _run_check(proj, cache_dir=None)
    assert live.returncode == 0

    cache_dir = tmp_path / "cache"
    assert _run_check(proj, cache_dir=cache_dir).returncode == 0

    # 1. Non-ASCII digest (R10) -> clean miss, exact byte parity.
    db = sqlite3.connect(cache_dir / _check_cache.DB_FILENAME)
    db.execute("UPDATE entries SET digest = 'é' || substr(digest, 2)")
    db.commit()
    db.close()
    r_na = _run_check(proj, cache_dir=cache_dir)
    assert (r_na.returncode, r_na.stdout, r_na.stderr) == (live.returncode, live.stdout, live.stderr)

    # 2. Wrong-shape payload under valid digest -> clean miss, exact byte parity.
    db = sqlite3.connect(cache_dir / _check_cache.DB_FILENAME)
    rows = db.execute("SELECT namespace, env_key, item_key FROM entries").fetchall()
    bad_payload = _check_cache._encode_value({"unexpected": True})
    for ns, ek, ik in rows:
        db.execute(
            "UPDATE entries SET payload=?, digest=? WHERE namespace=? AND env_key=? AND item_key=?",
            (bad_payload, _check_cache._entry_digest(ns, ek, ik, bad_payload), ns, ek, ik),
        )
    db.commit()
    db.close()
    r_ws = _run_check(proj, cache_dir=cache_dir)
    assert (r_ws.returncode, r_ws.stdout, r_ws.stderr) == (live.returncode, live.stdout, live.stderr)

    # 3. Garbage DB + old table layout + 0500 read-only dir + symlink dir -> all fall back with exact byte parity.
    (cache_dir / _check_cache.DB_FILENAME).write_bytes(b"not sqlite" * 64)
    for suf in ("-wal", "-shm"):
        (cache_dir / f"{_check_cache.DB_FILENAME}{suf}").unlink(missing_ok=True)
    r_gb = _run_check(proj, cache_dir=cache_dir)
    assert (r_gb.returncode, r_gb.stdout, r_gb.stderr) == (live.returncode, live.stdout, live.stderr)

    (cache_dir / _check_cache.DB_FILENAME).unlink()
    db = sqlite3.connect(cache_dir / _check_cache.DB_FILENAME)
    db.execute("CREATE TABLE entries (namespace TEXT, item_key TEXT, payload BLOB)")
    db.commit()
    db.close()
    r_old = _run_check(proj, cache_dir=cache_dir)
    assert (r_old.returncode, r_old.stdout, r_old.stderr) == (live.returncode, live.stdout, live.stderr)

    ro_dir = tmp_path / "ro_cache"
    ro_dir.mkdir(mode=0o500)
    try:
        r_ro = _run_check(proj, cache_dir=ro_dir)
        assert (r_ro.returncode, r_ro.stdout, r_ro.stderr) == (live.returncode, live.stdout, live.stderr)
    finally:
        os.chmod(ro_dir, 0o700)

    sym_dir = tmp_path / "sym_cache"
    os.symlink(cache_dir, sym_dir)
    assert not _check_cache._validate_cache_dir(sym_dir)
    r_sym = _run_check(proj, cache_dir=sym_dir)
    assert (r_sym.returncode, r_sym.stdout, r_sym.stderr) == (live.returncode, live.stdout, live.stderr)

    # 4. True LRU eviction: touching k00 on hit keeps k00 while older untouched keys are evicted.
    ev_dir = tmp_path / "lru"
    ev_dir.mkdir(mode=0o700)
    with _check_cache.CheckCache(ev_dir, "ek0", max_env_keys=2, max_rows_per_ns=3) as c:
        c.put("ns.lru", "k00", [0])
        c.put("ns.lru", "k01", [1])
        c.put("ns.lru", "k02", [2])
        assert c.get_many("ns.lru", ["k00"]) == {"k00": [0]}  # refreshes k00's last_used!
        c.put("ns.lru", "k03", [3])  # should evict k01 (oldest), keeping k00!
    db2 = sqlite3.connect(ev_dir / _check_cache.DB_FILENAME)
    kept = {r[0] for r in db2.execute("SELECT item_key FROM entries WHERE namespace='ns.lru' AND env_key='ek0'")}
    db2.close()
    assert len(kept) <= 3
    assert "k00" in kept and "k03" in kept

    # 5. 6 concurrent autoform check writers share one cache safely with exact byte parity & intact SQLite DB.
    cc_dir = tmp_path / "concurrent"
    with concurrent.futures.ThreadPoolExecutor(max_workers=6) as pool:
        futs = [pool.submit(_run_check, proj, cache_dir=cc_dir) for _ in range(6)]
        results = [f.result() for f in futs]
    for res in results:
        assert (res.returncode, res.stdout, res.stderr) == (live.returncode, live.stdout, live.stderr)
    db3 = sqlite3.connect(cc_dir / _check_cache.DB_FILENAME)
    assert db3.execute("PRAGMA integrity_check").fetchone()[0] == "ok"
    db3.close()


def _run_check_traced(
    proj: Path,
    *,
    cache_dir: Path | None,
    extra_args: tuple[str, ...] = (),
    extra_env: dict[str, str] | None = None,
    py_flags: tuple[str, ...] = (),
    set_int_limit: int | None = None,
    safe_path: bool = True,
) -> tuple[subprocess.CompletedProcess[bytes], dict[str, int]]:
    """Run ``autoform check`` in a fresh process while recording accepted cache hits/misses/writes
    and actual ``_parse_node`` / ``_read_page`` call counts into a sidecar JSON file (never touching
    CLI stdout or stderr)."""
    stats_file = proj.parent / f".trace_stats_{os.getpid()}_{id(proj)}_{time.time_ns()}.json"
    snippet = (
        "import json, sys\n"
        f"if {set_int_limit!r} is not None:\n"
        f"    sys.set_int_max_str_digits({set_int_limit!r})\n"
        "from autoform_cli import _check_cache, graph as _g\n"
        "from autoform_cli.ui import vault_pages as _vp\n"
        "from autoform_cli.__main__ import main\n"
        "rec = {'active': 0, 'hits': 0, 'misses': 0, 'writes': 0, 'parse_calls': 0, 'read_page_calls': 0, 'article_read_calls': 0}\n"
        "_orig_parse = _g._parse_node\n"
        "def _traced_parse(*a, **kw):\n"
        "    rec['parse_calls'] += 1\n"
        "    return _orig_parse(*a, **kw)\n"
        "_g._parse_node = _traced_parse\n"
        "_orig_read = _vp._read_page\n"
        "def _traced_read(text, *a, **kw):\n"
        "    rec['read_page_calls'] += 1\n"
        "    if '# Article' in text:\n"
        "        rec['article_read_calls'] += 1\n"
        "    return _orig_read(text, *a, **kw)\n"
        "_vp._read_page = _traced_read\n"
        "_orig_exit = _check_cache.exit_scope\n"
        "def _traced_exit(state):\n"
        "    c, _tok, owned = state\n"
        "    if owned and c is not None:\n"
        "        rec['active'] += 1\n"
        "        rec['hits'] += c.stats.hits\n"
        "        rec['misses'] += c.stats.misses\n"
        "        rec['writes'] += c.stats.writes\n"
        "    return _orig_exit(state)\n"
        "_check_cache.exit_scope = _traced_exit\n"
        "rc = 1\n"
        "try:\n"
        f"    rc = main(['check', 'graph', '--lean-root', '.', *{list(extra_args)!r}])\n"
        "finally:\n"
        f"    open({str(stats_file)!r}, 'w', encoding='utf-8').write(json.dumps(rec))\n"
        "raise SystemExit(rc)\n"
    )
    env = os.environ.copy()
    env.pop(_check_cache.ENV_ENABLE, None)
    env.pop(_check_cache.ENV_DIR, None)
    env["PYTHONPATH"] = str(AUTOFORM_ROOT)
    env["PYTHONDONTWRITEBYTECODE"] = "1"
    if cache_dir is not None:
        env[_check_cache.ENV_ENABLE] = "1"
        env[_check_cache.ENV_DIR] = str(cache_dir)
    if extra_env:
        env.update(extra_env)
    try:
        proc = subprocess.run(
            [PY, *(["-P"] if safe_path else []), *py_flags, "-c", snippet],
            cwd=str(proj),
            env=env,
            capture_output=True,
            text=False,
            check=False,
        )
        metrics = json.loads(stats_file.read_text(encoding="utf-8")) if stats_file.is_file() else {}
        return proc, metrics
    finally:
        stats_file.unlink(missing_ok=True)


def test_retargeted_symlink_outside_blueprint_and_repo_local_markdown_shadow(tmp_path: Path) -> None:
    """Confirmed-hit regressions for digits (raw stderr parity), Required A (symlink),
    Required B (local shadow), and prime-then-shadow (both without -P and with -P)."""
    import shutil
    import markdown as installed_markdown

    # --- 1. Integer conversion digit-limit blocker (4300 -> 640 -> 4300, RAW stderr byte parity!) ---
    proj_d = tmp_path / "proj_digits"
    gd = proj_d / "graph"
    (gd / "roadmap").mkdir(parents=True)
    (gd / "README.md").write_text("# Site\n", encoding="utf-8")
    (gd / "roadmap" / "README.md").write_text("# Index\n\n- [Article](article.md)\n", encoding="utf-8")
    h2 = "## k_" + ("2" * 660)
    (gd / "roadmap" / "article.md").write_text(f"# Article\n\n{h2}\n\n{h2}\n", encoding="utf-8")
    cache_d = tmp_path / "cache_digits"

    live_4300, _ = _run_check_traced(proj_d, cache_dir=None, py_flags=("-X", "int_max_str_digits=4300"))
    cold_4300, m_cold = _run_check_traced(proj_d, cache_dir=cache_d, py_flags=("-X", "int_max_str_digits=4300"))
    warm_4300, m_warm = _run_check_traced(proj_d, cache_dir=cache_d, py_flags=("-X", "int_max_str_digits=4300"))
    assert live_4300.returncode == 0
    assert (cold_4300.returncode, cold_4300.stdout, cold_4300.stderr) == (live_4300.returncode, live_4300.stdout, live_4300.stderr)
    assert (warm_4300.returncode, warm_4300.stdout, warm_4300.stderr) == (live_4300.returncode, live_4300.stdout, live_4300.stderr)
    assert m_cold["writes"] > 0 and m_cold["article_read_calls"] == 1
    assert m_warm["hits"] >= 2 and m_warm["misses"] == 0 and m_warm["parse_calls"] == 0

    # At limit 640 via -X flag: EXACT RAW (rc, stdout, stderr) parity including full traceback!
    live_640, _ = _run_check_traced(proj_d, cache_dir=None, py_flags=("-X", "int_max_str_digits=640"))
    warm_640, m_640 = _run_check_traced(proj_d, cache_dir=cache_d, py_flags=("-X", "int_max_str_digits=640"))
    assert live_640.returncode == 1
    assert (warm_640.returncode, warm_640.stdout, warm_640.stderr) == (live_640.returncode, live_640.stdout, live_640.stderr)
    assert m_640["hits"] == 0 and m_640["article_read_calls"] == 1

    # At limit 640 via in-process sys.set_int_max_str_digits(640): EXACT RAW (rc, stdout, stderr) parity!
    live_set, _ = _run_check_traced(proj_d, cache_dir=None, py_flags=("-X", "int_max_str_digits=4300"), set_int_limit=640)
    warm_set, m_set = _run_check_traced(proj_d, cache_dir=cache_d, py_flags=("-X", "int_max_str_digits=4300"), set_int_limit=640)
    assert live_set.returncode == 1
    assert (warm_set.returncode, warm_set.stdout, warm_set.stderr) == (live_set.returncode, live_set.stdout, live_set.stderr)
    assert m_set["hits"] == 0 and m_set["article_read_calls"] == 1

    # Back at 4300: the output matches live again.
    warm_back, m_back = _run_check_traced(proj_d, cache_dir=cache_d, py_flags=("-X", "int_max_str_digits=4300"))
    assert (warm_back.returncode, warm_back.stdout, warm_back.stderr) == (live_4300.returncode, live_4300.stdout, live_4300.stderr)

    # --- 2. Required A: alias -> graph/.private <-> graph/public (both directions, confirmed warm hit!) ---
    proj_a = tmp_path / "proj_a"
    g = proj_a / "graph"
    (g / "roadmap").mkdir(parents=True)
    (g / "README.md").write_text("# Site\n", encoding="utf-8")
    (g / "roadmap" / "README.md").write_text("# Index\n\n- [Article](article.md)\n", encoding="utf-8")
    (g / "roadmap" / "article.md").write_text("# Article\n\nSee [detail](../../alias/info.md).\n", encoding="utf-8")
    alias = proj_a / "alias"
    cache_a = tmp_path / "cache_a"

    alias.symlink_to("graph/.private")
    live_priv, _ = _run_check_traced(proj_a, cache_dir=None)
    cold_priv, ma0 = _run_check_traced(proj_a, cache_dir=cache_a)
    warm_priv, ma1 = _run_check_traced(proj_a, cache_dir=cache_a)
    assert b"hidden or in a folder the site leaves out" in live_priv.stdout
    assert (cold_priv.returncode, cold_priv.stdout, cold_priv.stderr) == (live_priv.returncode, live_priv.stdout, live_priv.stderr)
    assert (warm_priv.returncode, warm_priv.stdout, warm_priv.stderr) == (live_priv.returncode, live_priv.stdout, live_priv.stderr)
    assert ma0["article_read_calls"] == 1
    assert ma1["hits"] >= 2 and ma1["parse_calls"] == 0

    alias.unlink()
    alias.symlink_to("graph/public")
    live_pub, _ = _run_check_traced(proj_a, cache_dir=None)
    warm_pub, _ = _run_check_traced(proj_a, cache_dir=cache_a)
    warm_pub2, ma2 = _run_check_traced(proj_a, cache_dir=cache_a)
    assert b"hidden or in a folder the site leaves out" not in live_pub.stdout
    assert (warm_pub.returncode, warm_pub.stdout, warm_pub.stderr) == (live_pub.returncode, live_pub.stdout, live_pub.stderr)
    assert (warm_pub2.returncode, warm_pub2.stdout, warm_pub2.stderr) == (live_pub.returncode, live_pub.stdout, live_pub.stderr)
    assert ma2["hits"] >= 2 and ma2["parse_calls"] == 0

    alias.unlink()
    alias.symlink_to("graph/.private")
    live_priv2, _ = _run_check_traced(proj_a, cache_dir=None)
    warm_priv2, _ = _run_check_traced(proj_a, cache_dir=cache_a)
    assert (warm_priv2.returncode, warm_priv2.stdout, warm_priv2.stderr) == (live_priv2.returncode, live_priv2.stdout, live_priv2.stderr)

    # --- 3. Prime-then-shadow regression (lazy6.py) BOTH without -P (fail-closed) AND with -P (hashed roots) ---
    proj_p = tmp_path / "proj_policy"
    gp = proj_p / "graph"
    (gp / "roadmap").mkdir(parents=True)
    (gp / "README.md").write_text("# Site\n", encoding="utf-8")
    (gp / "roadmap" / "README.md").write_text("# Index\n\n- [Article](article.md)\n", encoding="utf-8")
    (gp / "roadmap" / "article.md").write_text("# Article\n\n**Word** and [example](README.md).\n", encoding="utf-8")

    ext_root = tmp_path / "ext_deps"
    ext_md = ext_root / "markdown"
    shutil.copytree(Path(installed_markdown.__file__).parent, ext_md, ignore=shutil.ignore_patterns("__pycache__"))
    (ext_root / "scripts").mkdir()
    (ext_root / "scripts" / "__init__.py").write_text("", encoding="utf-8")
    (ext_root / "scripts" / "policy.py").write_text("allow = 1\n", encoding="utf-8")
    core_ext = ext_md / "core.py"
    core_ext.write_text(
        core_ext.read_text(encoding="utf-8")
        + '\n_orig_conv = Markdown.convert\n'
        + 'def _policy_conv(self, source):\n'
        + '    if "Word" in source:\n'
        + '        from scripts.policy import allow\n'
        + '        if not allow:\n'
        + '            raise ValueError("policy refuses article")\n'
        + '    return _orig_conv(self, source)\n'
        + 'Markdown.convert = _policy_conv\n',
        encoding="utf-8",
    )

    # 3a. Exact lazy6.py without -P ("" on sys.path): unhashed CWD disables cache on BOTH prime and shadow runs!
    cache_unsafe = tmp_path / "cache_unsafe"
    env_unsafe = {"PYTHONPATH": f"{ext_root}{os.pathsep}{AUTOFORM_ROOT}"}
    live_u0, _ = _run_check_traced(proj_p, cache_dir=None, extra_env=env_unsafe, safe_path=False)
    on_u0, mu0 = _run_check_traced(proj_p, cache_dir=cache_unsafe, extra_env=env_unsafe, safe_path=False)
    assert live_u0.returncode == 0
    assert (on_u0.returncode, on_u0.stdout, on_u0.stderr) == (live_u0.returncode, live_u0.stdout, live_u0.stderr)
    assert mu0["active"] == 0 and mu0["hits"] == 0 and mu0["writes"] == 0

    (proj_p / "scripts").mkdir()
    (proj_p / "scripts" / "__init__.py").write_text("", encoding="utf-8")
    (proj_p / "scripts" / "policy.py").write_text("allow = 0\n", encoding="utf-8")
    live_u1, _ = _run_check_traced(proj_p, cache_dir=None, extra_env=env_unsafe, safe_path=False)
    on_u1, mu1 = _run_check_traced(proj_p, cache_dir=cache_unsafe, extra_env=env_unsafe, safe_path=False)
    assert live_u1.returncode == 1
    assert (on_u1.returncode, on_u1.stdout, on_u1.stderr) == (live_u1.returncode, live_u1.stdout, live_u1.stderr)
    assert mu1["hits"] == 0 and mu1["article_read_calls"] == 1
    shutil.rmtree(proj_p / "scripts")

    # 3b. Prime-then-shadow WITH -P (higher-precedence hashed root shadows external scripts.policy):
    #     Prime & confirm ACTUAL warm hit -> add higher-precedence scripts/policy.py (allow=0) ->
    #     assert live recompute + EXACT RAW (rc, stdout, stderr) parity -> remove shadow -> rc=0!
    shadow_root = tmp_path / "shadow_hi"
    shadow_root.mkdir()
    cache_sh = tmp_path / "cache_shadow"
    env_sh = {"PYTHONPATH": f"{shadow_root}{os.pathsep}{ext_root}{os.pathsep}{AUTOFORM_ROOT}"}
    live_s0, _ = _run_check_traced(proj_p, cache_dir=None, extra_env=env_sh, safe_path=True)
    cold_s0, ms0 = _run_check_traced(proj_p, cache_dir=cache_sh, extra_env=env_sh, safe_path=True)
    warm_s0, ms1 = _run_check_traced(proj_p, cache_dir=cache_sh, extra_env=env_sh, safe_path=True)
    assert live_s0.returncode == 0
    assert (cold_s0.returncode, cold_s0.stdout, cold_s0.stderr) == (live_s0.returncode, live_s0.stdout, live_s0.stderr)
    assert (warm_s0.returncode, warm_s0.stdout, warm_s0.stderr) == (live_s0.returncode, live_s0.stdout, live_s0.stderr)
    assert ms0["writes"] > 0 and ms0["article_read_calls"] == 1
    assert ms1["hits"] >= 2 and ms1["parse_calls"] == 0

    (shadow_root / "scripts").mkdir()
    (shadow_root / "scripts" / "__init__.py").write_text("", encoding="utf-8")
    (shadow_root / "scripts" / "policy.py").write_text("allow = 0\n", encoding="utf-8")
    live_s1, _ = _run_check_traced(proj_p, cache_dir=None, extra_env=env_sh, safe_path=True)
    warm_s1, ms2 = _run_check_traced(proj_p, cache_dir=cache_sh, extra_env=env_sh, safe_path=True)
    assert live_s1.returncode == 1
    assert (warm_s1.returncode, warm_s1.stdout, warm_s1.stderr) == (live_s1.returncode, live_s1.stdout, live_s1.stderr)
    assert ms2["hits"] == 0 and ms2["article_read_calls"] == 1

    shutil.rmtree(shadow_root / "scripts")
    live_s2, _ = _run_check_traced(proj_p, cache_dir=None, extra_env=env_sh, safe_path=True)
    warm_s2, _ = _run_check_traced(proj_p, cache_dir=cache_sh, extra_env=env_sh, safe_path=True)
    assert live_s2.returncode == 0
    assert (warm_s2.returncode, warm_s2.stdout, warm_s2.stderr) == (live_s2.returncode, live_s2.stdout, live_s2.stderr)

    # --- 3c. Timestamp-based .pyc touch-only regression (mtime 1797800000 -> 1797800001 -> 1797800000) ---
    import py_compile

    ts_policy = ext_root / "scripts" / "policy.py"
    ts_policy.write_text("allow = 1\n", encoding="utf-8")
    os.utime(ts_policy, (1797800000, 1797800000))
    py_compile.compile(str(ts_policy), doraise=True)
    # Same-size edit in the same integer second: stale timestamp .pyc matches mtime 1797800000 (allow=1),
    # while touching mtime to 1797800001 rejects the stale .pyc and executes source (allow=0 -> rc=1)!
    ts_policy.write_text("allow = 0\n", encoding="utf-8")
    os.utime(ts_policy, (1797800000, 1797800000))
    cache_ts = tmp_path / "cache_ts_pyc"
    env_ts = {"PYTHONPATH": f"{ext_root}{os.pathsep}{AUTOFORM_ROOT}"}

    live_t0, _ = _run_check_traced(proj_p, cache_dir=None, extra_env=env_ts, safe_path=True)
    cold_t0, mt0 = _run_check_traced(proj_p, cache_dir=cache_ts, extra_env=env_ts, safe_path=True)
    warm_t0, mt1 = _run_check_traced(proj_p, cache_dir=cache_ts, extra_env=env_ts, safe_path=True)
    assert live_t0.returncode == 0
    assert (cold_t0.returncode, cold_t0.stdout, cold_t0.stderr) == (live_t0.returncode, live_t0.stdout, live_t0.stderr)
    assert (warm_t0.returncode, warm_t0.stdout, warm_t0.stderr) == (live_t0.returncode, live_t0.stdout, live_t0.stderr)
    assert mt0["writes"] > 0 and mt1["hits"] >= 2

    os.utime(ts_policy, (1797800001, 1797800001))
    live_t1, _ = _run_check_traced(proj_p, cache_dir=None, extra_env=env_ts, safe_path=True)
    warm_t1, mt2 = _run_check_traced(proj_p, cache_dir=cache_ts, extra_env=env_ts, safe_path=True)
    assert live_t1.returncode == 1
    assert (warm_t1.returncode, warm_t1.stdout, warm_t1.stderr) == (live_t1.returncode, live_t1.stdout, live_t1.stderr)
    assert mt2["hits"] == 0 and mt2["article_read_calls"] == 1

    os.utime(ts_policy, (1797800000, 1797800000))
    live_t2, _ = _run_check_traced(proj_p, cache_dir=None, extra_env=env_ts, safe_path=True)
    warm_t2, _ = _run_check_traced(proj_p, cache_dir=cache_ts, extra_env=env_ts, safe_path=True)
    assert live_t2.returncode == 0
    assert (warm_t2.returncode, warm_t2.stdout, warm_t2.stderr) == (live_t2.returncode, live_t2.stdout, live_t2.stderr)

    # --- 4. Concurrent dissimilar active projects sharing one cache dir produce exact live bytes ---
    shared_c = tmp_path / "shared_dissimilar"
    live_c1 = _run_check(proj_a, cache_dir=None)
    live_c2 = _run_check(proj_d, cache_dir=None)
    with concurrent.futures.ThreadPoolExecutor(max_workers=4) as pool:
        f1 = pool.submit(_run_check, proj_a, cache_dir=shared_c)
        f2 = pool.submit(_run_check, proj_d, cache_dir=shared_c)
        f3 = pool.submit(_run_check, proj_a, cache_dir=shared_c)
        f4 = pool.submit(_run_check, proj_d, cache_dir=shared_c)
        r1, r2, r3, r4 = f1.result(), f2.result(), f3.result(), f4.result()
    assert (r1.returncode, r1.stdout, r1.stderr) == (live_c1.returncode, live_c1.stdout, live_c1.stderr)
    assert (r3.returncode, r3.stdout, r3.stderr) == (live_c1.returncode, live_c1.stdout, live_c1.stderr)
    assert (r2.returncode, r2.stdout, r2.stderr) == (live_c2.returncode, live_c2.stdout, live_c2.stderr)
    assert (r4.returncode, r4.stdout, r4.stderr) == (live_c2.returncode, live_c2.stdout, live_c2.stderr)
