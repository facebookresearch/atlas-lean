from __future__ import annotations

import json
from pathlib import Path

import pytest

import autoform_cli.project._lake_metadata as project_lake_metadata
import autoform_cli.project._snapshot as project_snapshot

MATHLIB_URL = "https://github.com/leanprover-community/mathlib4"
COMMIT = "905b95818eb32af7874a58b427f50c1711a5e96c"
LAKEFILE = (
    'name = "Example"\nversion = "0.1.0"\n\n'
    '[[require]]\nname = "mathlib"\nscope = "leanprover-community"\nrev = "v4.32.2"\n\n'
    '[[lean_lib]]\nname = "Example"\n\n'
    '[[lean_exe]]\nname = "example"\n'
)


def _mathlib(rev: str = COMMIT, input_rev: str = "v4.32.2", url: str = MATHLIB_URL, **fields: object) -> dict:
    """A Mathlib entry spelled the way Lake 4.32 writes it."""

    entry = {
        "url": url,
        "type": "git",
        "subDir": None,
        "scope": "",
        "rev": rev,
        "name": "mathlib",
        "manifestFile": "lake-manifest.json",
        "inputRev": input_rev,
        "inherited": False,
        "configFile": "lakefile.lean",
    }
    return {**entry, **fields}


def _write_manifest(root: Path, *packages: dict, version: object = "1.1.0") -> None:
    (root / "lake-manifest.json").write_text(
        json.dumps({"version": version, "packagesDir": ".lake/packages", "packages": list(packages)}),
        encoding="utf-8",
    )


def _project(
    tmp_path: Path,
    *,
    lakefile: str | None = LAKEFILE,
    toolchain: str | None = "leanprover/lean4:v4.32.2\n",
    manifest: tuple[dict, ...] | None = (_mathlib(),),
) -> Path:
    root = tmp_path / "project"
    root.mkdir()
    if lakefile is not None:
        (root / "lakefile.toml").write_text(lakefile, encoding="utf-8")
    if toolchain is not None:
        (root / "lean-toolchain").write_text(toolchain, encoding="utf-8")
    if manifest is not None:
        _write_manifest(root, *manifest)
    return root


@pytest.mark.parametrize(
    ("value", "parts"),
    [
        # As in Lean, and unlike lean.py's source grammar, a quoted component may hold `«`.
        ("««a»", (("str", "«a"),)),
        # A quoted component ends at the first `»`.
        ("«a».«b»", (("str", "a"), ("str", "b"))),
        ("xⱼ", (("str", "xⱼ"),)),
        ("ⱼ", None),
        # Unlike lean.py's source grammar, a component may be a number.
        ("Qq.01", (("str", "Qq"), ("num", "1"))),
        ("λ", None),
        ("a.Π", None),
        ("a.", None),
        ("«a", None),
        ("1a", None),
    ],
)
def test_lake_names_split_as_lean_splits_them(value: str, parts: tuple[tuple[str, str], ...] | None) -> None:
    assert project_lake_metadata._split_lean_name(value) == parts


def test_decision_files_are_captured_byte_for_byte(tmp_path: Path) -> None:
    # Windows opens a file in text mode unless asked otherwise, which turns
    # CRLF into LF and stops reading at 0x1A.
    root = _project(tmp_path)
    data = b"leanprover/lean4:v4.32.2\r\n\x1a\n"
    (root / "lean-toolchain").write_bytes(data)

    assert project_snapshot.capture_decision_snapshot(root).file("lean-toolchain").content == data
