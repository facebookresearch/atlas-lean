from __future__ import annotations

import os
from contextlib import AbstractContextManager
from pathlib import Path

import pytest

from autoform_cli.library.index import INDEX_FILE
from autoform_cli.library.listing import list_libraries
from tests.library_fixture import MATHLIB_REV, REV, checkout, entry, make_library, manifest


def _with_more_packages(tmp_path: Path):
    library = make_library(tmp_path)
    (library.project / "lake-manifest.json").write_text(
        manifest(
            [
                entry("atlas"),
                entry("mathlib", MATHLIB_REV, inherited=True),
                entry("local", path="../local"),
                entry("absent"),
            ]
        ),
        encoding="utf-8",
    )
    checkout(library.project, "mathlib", MATHLIB_REV)
    return library


def test_each_locked_package_is_listed_with_whether_search_can_use_it(tmp_path: Path) -> None:
    library = _with_more_packages(tmp_path)

    listing = list_libraries(library.project)

    rows = [(item.name, item.type, item.revision, item.index, item.usable, item.reason) for item in listing.packages]
    assert rows == [
        ("absent", "git", REV, False, False, "it is not checked out"),
        ("atlas", "git", REV, True, True, None),
        ("local", "path", None, False, False, "it is a path dependency, which has no locked revision"),
        ("mathlib", "git", MATHLIB_REV, False, False, f"it has no index ({INDEX_FILE})"),
    ]


def test_a_package_with_an_index_search_would_refuse_is_not_usable(tmp_path: Path) -> None:
    library = make_library(tmp_path)
    (library.root / "Lib/Convex.lean").write_text("theorem changed : True := trivial\n", encoding="utf-8")

    (atlas,) = [item for item in list_libraries(library.project).packages if item.name == "atlas"]

    assert (atlas.index, atlas.usable) == (True, False)
    assert atlas.reason == "1 source file differs from its index: Lib/Convex.lean"


def test_listing_starts_no_process_and_writes_nothing(
    tmp_path: Path, no_side_effects: AbstractContextManager[None]
) -> None:
    library = _with_more_packages(tmp_path)

    with no_side_effects:
        list_libraries(library.project)


def test_a_package_whose_checkout_cannot_be_read_does_not_hide_the_others(tmp_path: Path) -> None:
    library = _with_more_packages(tmp_path)
    git = library.root / ".git"
    try:
        if os.name == "nt" or (hasattr(os, "geteuid") and os.geteuid() == 0):
            pytest.skip("chmod 000 does not deny access here")
        git.chmod(0)
        packages = {item.name: item for item in list_libraries(library.project).packages}
    finally:
        git.chmod(0o755)

    assert (packages["atlas"].usable, packages["atlas"].reason) == (False, "its checkout cannot be read")
    assert packages["absent"].reason == "it is not checked out"


@pytest.mark.parametrize("layout", ["checkout", "gitdir-folder", "long-gitdir"])
def test_a_checkout_that_cannot_be_examined_is_unreadable_on_every_python(tmp_path: Path, layout: str) -> None:
    # From Python 3.14, is_dir() and is_file() read a path they cannot examine as absent, which called each of these
    # "not a Git checkout". Before 3.14 they raised for any error but a missing path, which is still the answer.
    if os.name == "nt" or (layout != "long-gitdir" and hasattr(os, "geteuid") and os.geteuid() == 0):
        pytest.skip("chmod does not deny access here, and Windows refuses a long name as an invalid one")
    library = _with_more_packages(tmp_path)
    locked = None
    if layout == "checkout":
        locked = library.root
    elif layout == "gitdir-folder":
        locked = tmp_path / "locked"
        locked.mkdir()
        (library.root / ".git").rename(locked / "gitdir")
        (library.root / ".git").write_text(f"gitdir: {locked / 'gitdir'}\n", encoding="utf-8")
    else:
        (library.root / ".git").rename(tmp_path / "moved-git")
        # Past every file system's limit for one name, so it is too long, not missing.
        (library.root / ".git").write_text("gitdir: " + "g" * 300 + "\n", encoding="utf-8")
    try:
        if locked is not None:
            locked.chmod(0o600)
        packages = {item.name: item for item in list_libraries(library.project).packages}
    finally:
        if locked is not None:
            locked.chmod(0o755)

    assert (packages["atlas"].usable, packages["atlas"].reason) == (False, "its checkout cannot be read")
