"""lake_config: the library targets read from lakefile.toml, and the one safe read of that file."""

from __future__ import annotations

import os
import stat
import threading
from pathlib import Path

import pytest

from autoform_cli import lake_config
from autoform_cli.lake_config import LakeConfigError, LeanLibrary, lean_libraries, module_of

_LAKEFILE = """name = "project"
srcDir = "src"

[[lean_lib]]
name = "Main"

[[lean_lib]]
name = "Extra"
srcDir = "extra"
roots = ["Extra", "Other"]
globs = ["Extra.+", "Other"]
"""


def _lakefile(root: Path, text: str = _LAKEFILE) -> Path:
    root.mkdir(parents=True, exist_ok=True)
    path = root / "lakefile.toml"
    path.write_text(text, encoding="utf-8")
    return path


def test_the_library_targets_are_read_from_a_regular_lakefile_toml(tmp_path: Path) -> None:
    _lakefile(tmp_path)

    libraries = lean_libraries(tmp_path)

    root = tmp_path.resolve()
    assert libraries == (
        LeanLibrary(name="Main", src_dir=root / "src", roots=("Main",)),
        LeanLibrary(name="Extra", src_dir=root / "src/extra", roots=("Extra", "Other"), globs=("Extra.+", "Other")),
    )
    assert module_of(root / "src/Main.lean", libraries) == "Main"
    # A root's submodules build as it imports them; a file no root or glob reaches is no module.
    assert module_of(root / "src/Main/Basic.lean", libraries) == "Main.Basic"
    assert module_of(root / "src/Stray.lean", libraries) is None
    assert module_of(root / "src/extra/Extra/Deep/A.lean", libraries) == "Extra.Deep.A"
    assert module_of(root / "src/extra/Other.lean", libraries) == "Other"


def test_a_package_without_library_targets_is_its_own_library(tmp_path: Path) -> None:
    _lakefile(tmp_path, 'name = "project"\n')

    assert lean_libraries(tmp_path) == (LeanLibrary(name="project", src_dir=tmp_path.resolve(), roots=("project",)),)


def test_a_project_with_a_lakefile_lean_is_refused(tmp_path: Path) -> None:
    _lakefile(tmp_path)
    (tmp_path / "lakefile.lean").write_text("import Lake\n", encoding="utf-8")

    with pytest.raises(LakeConfigError, match="has a lakefile.lean, which only Lake can read"):
        lean_libraries(tmp_path)


def test_a_project_without_a_lakefile_is_refused(tmp_path: Path) -> None:
    with pytest.raises(LakeConfigError, match="no lakefile.toml"):
        lean_libraries(tmp_path)


@pytest.mark.skipif(not hasattr(os, "symlink"), reason="symbolic links")
def test_a_lakefile_that_is_a_symbolic_link_is_refused(tmp_path: Path) -> None:
    target = _lakefile(tmp_path / "elsewhere")
    (tmp_path / "project").mkdir()
    try:
        (tmp_path / "project" / "lakefile.toml").symlink_to(target)
    except OSError:
        pytest.skip("this system cannot make a symbolic link")

    with pytest.raises(LakeConfigError, match="not a regular file"):
        lean_libraries(tmp_path / "project")


@pytest.mark.skipif(not hasattr(os, "mkfifo"), reason="FIFOs")
def test_a_lakefile_that_is_a_fifo_is_refused_without_waiting_on_it(tmp_path: Path) -> None:
    os.mkfifo(tmp_path / "lakefile.toml")

    with pytest.raises(LakeConfigError, match="not a regular file"):
        lean_libraries(tmp_path)


def test_a_lakefile_rewritten_while_it_is_read_is_refused(tmp_path: Path, monkeypatch: pytest.MonkeyPatch) -> None:
    path = _lakefile(tmp_path)
    original = lake_config._read_once
    reads = 0

    def rewritten_after_the_first_read(target: Path):
        nonlocal reads
        reads += 1
        result = original(target)
        if reads == 1:
            target.write_text(_LAKEFILE + "\n# edited\n", encoding="utf-8")
        return result

    monkeypatch.setattr(lake_config, "_read_once", rewritten_after_the_first_read)

    with pytest.raises(LakeConfigError, match="changed while it was read"):
        lean_libraries(tmp_path)
    assert reads == 2 and path.is_file()


def test_a_lakefile_swapped_for_another_file_between_its_check_and_its_opening_is_refused(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    path = _lakefile(tmp_path)
    other = tmp_path / "other.toml"
    other.write_text(_LAKEFILE, encoding="utf-8")
    real_open = os.open

    def swapped_open(target, flags, *args, **kwargs):
        if Path(target) == path:
            os.replace(other, path)
        return real_open(target, flags, *args, **kwargs)

    monkeypatch.setattr(lake_config.os, "open", swapped_open)

    with pytest.raises(LakeConfigError, match="changed while it was read"):
        lean_libraries(tmp_path)


def _swapped_between_its_check_and_its_opening(monkeypatch: pytest.MonkeyPatch, path: Path, swap, restore=None) -> None:
    """Run ``swap`` each time the read's ``lstat`` finds a regular file at ``path``, before it opens the path, and
    ``restore`` once that opening is over."""

    real_lstat, real_open = os.lstat, os.open

    def checked(target, *args, **kwargs):
        named = real_lstat(target, *args, **kwargs)
        if Path(target) == path and stat.S_ISREG(named.st_mode):
            swap()
        return named

    def opened(target, flags, *args, **kwargs):
        try:
            return real_open(target, flags, *args, **kwargs)
        finally:
            if restore is not None and Path(target) == path:
                restore()

    monkeypatch.setattr(lake_config.os, "lstat", checked)
    monkeypatch.setattr(lake_config.os, "open", opened)


def test_a_lakefile_swapped_for_a_link_to_the_same_file_is_refused(tmp_path: Path, monkeypatch: pytest.MonkeyPatch) -> None:
    """The link reaches the very file the check named, so only not following links refuses it."""
    path = _lakefile(tmp_path)
    moved = tmp_path / "moved.toml"

    def swap() -> None:
        os.replace(path, moved)
        path.symlink_to(moved)

    def restore() -> None:
        path.unlink()
        os.replace(moved, path)

    _swapped_between_its_check_and_its_opening(monkeypatch, path, swap, restore)

    with pytest.raises(LakeConfigError, match="cannot read"):
        lean_libraries(tmp_path)


def test_a_lakefile_swapped_for_a_fifo_is_refused_without_waiting_on_it(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    path = _lakefile(tmp_path)

    def swap() -> None:
        os.replace(path, tmp_path / "moved.toml")
        os.mkfifo(path)

    _swapped_between_its_check_and_its_opening(monkeypatch, path, swap)
    outcome: list[BaseException | None] = []

    def read() -> None:
        try:
            lean_libraries(tmp_path)
            outcome.append(None)
        except BaseException as error:  # handed to the test's thread
            outcome.append(error)

    reader = threading.Thread(target=read, daemon=True)
    reader.start()
    reader.join(timeout=30)
    if reader.is_alive():
        # Opening the write end releases a read that waits for a writer.
        os.close(os.open(path, os.O_WRONLY | os.O_NONBLOCK))
        reader.join(timeout=30)
        pytest.fail("the read waited on the FIFO")
    assert isinstance(outcome[0], LakeConfigError) and "not a regular file" in str(outcome[0])


def test_a_lakefile_over_the_limit_is_refused(tmp_path: Path, monkeypatch: pytest.MonkeyPatch) -> None:
    _lakefile(tmp_path)
    monkeypatch.setattr(lake_config, "_LIMIT", 16)

    with pytest.raises(LakeConfigError, match="over the 16-byte limit"):
        lean_libraries(tmp_path)


def test_a_lakefile_that_is_not_toml_is_refused(tmp_path: Path) -> None:
    _lakefile(tmp_path, "name = \n")

    with pytest.raises(LakeConfigError, match="cannot parse the Lake configuration"):
        lean_libraries(tmp_path)
