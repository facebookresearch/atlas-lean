"""autoform_cli.moved: the move ledger's resolution for the whole-project map (map_table, map_moved), and render's use
of it (graph_pages.moved_addresses). scripts/graph/test_cards.py tests the replay itself."""

from __future__ import annotations

import json
import os
import shutil
import subprocess
import tempfile
import unittest
from pathlib import Path

from autoform_cli import moved
from autoform_cli.ui import graph_pages

_GIT_ENV = {"PATH": os.environ.get("PATH", "/usr/bin:/bin"), "HOME": "/nonexistent", "GIT_CONFIG_GLOBAL": "/dev/null",
            "GIT_CONFIG_NOSYSTEM": "1", "GIT_TERMINAL_PROMPT": "0", "LANG": "C.UTF-8"}
_IDS = [f"af_{index:024x}" for index in range(1, 9)]


def _git(root: Path, *args: str) -> None:
    subprocess.run(["git", "-c", "user.name=Test", "-c", "user.email=test@example.invalid", "-c", "core.hooksPath=/dev/null",
                    "-C", str(root), *args], check=True, capture_output=True, env=_GIT_ENV)


def _checkout(top: Path, rows: list[dict[str, str]], replacements: dict[str, dict[str, str]] | None = None) -> Path:
    """A committed checkout with the move ledger ``rows``, a links folder, and the ledger check's receipt of it, which
    names where each of ``replacements`` lives now."""
    root = top / "repo"
    (root / "scripts").mkdir(parents=True)
    (root / moved.LEDGER).write_text("".join(json.dumps(row) + "\n" for row in rows), encoding="utf-8")
    (root / moved.LINKS).mkdir(parents=True)
    (root / moved.LINKS / "A.jsonl").write_text('{"id": "' + _IDS[0] + '", "subject": []}\n', encoding="utf-8")
    _git(root, "init", "-q")
    _git(root, "add", "-A")
    _git(root, "commit", "-q", "-m", "ledger")
    files = moved.ledger_files(root)
    receipt = {"schema": moved.RECEIPT_SCHEMA, "commit": moved.head_commit(root), "ledger_sha256": moved.ledger_digest(files),
               "annotations_sha256": moved.links_digest(root / moved.LINKS), "cards": {}, "cards_complete": True,
               "replacements": replacements or {}}
    (root / "build").mkdir()
    (root / moved.RECEIPT).write_text(json.dumps(receipt), encoding="utf-8")
    return root


# What render publishes now: the roadmap, A, the folder A/new with its page p, and A/q.
_INDEX = {"schema": moved.INDEX_SCHEMA, "nodes": [
    {"id": "roadmap", "kind": "scope", "route": "../roadmap/index.html"},
    {"id": "A", "kind": "scope", "route": "../roadmap/A/index.html"},
    {"id": "A/new", "kind": "scope", "route": "../roadmap/A/new/index.html"},
    {"id": "A/new/p", "kind": "node", "route": "../roadmap/A/new/index.html#p"},
    {"id": "A/q", "kind": "node", "route": "../roadmap/A/q.html"},
]}
# A/old moved to A/new with its page p, as the ledger moves a folder (a row for the folder and one for each page
# inside it); A/old/r went to A/q on its own.
_ROWS = [
    {"folder": "A/old", "to": "A/new", "article_id": _IDS[1]},
    {"page": "A/old/p", "to": "A/new/p", "article_id": _IDS[2]},
    {"page": "A/old/r", "to": "A/q", "article_id": _IDS[3]},
]
_TABLE = {"folders": {"A/old": "A/new"}, "pages": {"A/old/r": "A/q"}}


class LinksDigest(unittest.TestCase):
    def test_a_rows_own_file_counts_by_its_path_below_the_folder(self) -> None:
        with tempfile.TemporaryDirectory() as top:
            links = Path(top) / "links"
            (links / "00").mkdir(parents=True)
            row = links / "00" / f"{_IDS[0]}.json"
            row.write_text('{"subject": [], "id": "' + _IDS[0] + '"}\n', encoding="utf-8")
            first = moved.links_digest(links)
            # No row's file: another name, or a row's name in another id's folder.
            (links / "00" / "notes.txt").write_text("x", encoding="utf-8")
            (links / "01").mkdir()
            (links / "01" / f"{_IDS[0]}.json").write_text("{}\n", encoding="utf-8")
            self.assertEqual(moved.links_digest(links), first)
            row.write_text('{"subject": [], "id": "' + _IDS[0] + '", "x": 1}\n', encoding="utf-8")
            self.assertNotEqual(moved.links_digest(links), first)


class MapTable(unittest.TestCase):
    def test_a_page_its_moved_folder_already_leads_to_is_left_out_and_live_ids_are_never_moved(self) -> None:
        pages = moved.Pages(moved.read_index(_INDEX))
        found = {("folder", "A/old"): "A/new", ("page", "A/old/p"): "A/new/p", ("page", "A/old/r"): "A/q",
                 # A page that leads to itself, and an old address that is a live node again, are the map's as they are.
                 ("page", "A/q"): "A/q", ("folder", "A/new"): "A/new/p"}
        self.assertEqual(moved.map_table(found, pages), _TABLE)

    def test_a_page_whose_folder_moved_elsewhere_than_it_keeps_its_own_entry(self) -> None:
        pages = moved.Pages(moved.read_index(_INDEX))
        found = {("folder", "A/old"): "A/new", ("page", "A/old/p"): "A/q", ("page", "A/oldish/p"): "A/new/p"}
        self.assertEqual(moved.map_table(found, pages),
                         {"folders": {"A/old": "A/new"}, "pages": {"A/old/p": "A/q", "A/oldish/p": "A/new/p"}})


class MapMoved(unittest.TestCase):
    def setUp(self) -> None:
        self.top = Path(tempfile.mkdtemp())
        self.addCleanup(shutil.rmtree, self.top, True)
        self.served = lambda folder: False

    def test_the_ledger_checked_against_its_receipt_leads_each_old_address_where_it_went(self) -> None:
        root = _checkout(self.top, _ROWS)
        self.assertEqual(moved.map_moved(root, _INDEX, self.served), _TABLE)

    def test_without_a_ledger_nothing_moved(self) -> None:
        self.assertIsNone(moved.map_moved(self.top, _INDEX, self.served))

    def test_a_chain_of_moves_leads_each_old_address_to_the_last(self) -> None:
        # One article moved twice: A/x to A/y, then A/y to A/z, which render publishes now.
        rows = [{"page": "A/x", "to": "A/y", "article_id": _IDS[4]}, {"page": "A/y", "to": "A/z", "article_id": _IDS[4]}]
        index = {**_INDEX, "nodes": [*_INDEX["nodes"], {"id": "A/z", "kind": "node", "route": "../roadmap/A/z.html"}]}
        root = _checkout(self.top, rows)
        self.assertEqual(moved.map_moved(root, index, self.served), {"folders": {}, "pages": {"A/x": "A/z", "A/y": "A/z"}})

    def test_a_retired_statement_leads_where_the_receipt_says_its_replacement_lives(self) -> None:
        # The statement at A/old-thm was retired for another, which the ledger check finds at A/q now.
        rows = [{"statement": _IDS[5], "page": "A/old-thm", "replaced_by": _IDS[6]}]
        root = _checkout(self.top, rows, replacements={_IDS[6]: {"kind": "page", "node": "A/q"}})
        self.assertEqual(moved.map_moved(root, _INDEX, self.served), {"folders": {}, "pages": {"A/old-thm": "A/q"}})

    def test_a_receipt_of_another_commit_or_none_is_refused(self) -> None:
        root = _checkout(self.top, _ROWS)
        (root / "graph" / "x.md").write_text("x\n", encoding="utf-8")
        _git(root, "add", "-A")
        _git(root, "commit", "-q", "-m", "later")
        with self.assertRaisesRegex(moved.CardDataError, "not the ledger check of the commit being built"):
            moved.map_moved(root, _INDEX, self.served)
        (root / moved.RECEIPT).unlink()
        with self.assertRaisesRegex(moved.CardDataError, "there is no build/card-moves.json"):
            moved.map_moved(root, _INDEX, self.served)


class RenderUse(unittest.TestCase):
    def setUp(self) -> None:
        self.top = Path(tempfile.mkdtemp())
        self.addCleanup(shutil.rmtree, self.top, True)
        self.site = self.top / "site-src"
        (self.site / "dependencies").mkdir(parents=True)
        self.index = self.site / moved.INDEX
        self.index.write_text(json.dumps(_INDEX), encoding="utf-8")

    def served(self, folder: str) -> bool:
        """Whether the book published the folder's page: none here."""
        return (self.site / moved.ROOT / folder / "README.md").is_file()

    def test_render_reads_the_search_index_it_wrote_and_the_repositorys_ledger(self) -> None:
        root = _checkout(self.top, _ROWS)
        warnings: list[str] = []
        self.assertEqual(graph_pages.moved_addresses(root, self.index, self.served, warnings), _TABLE)
        self.assertEqual(warnings, [])

    def test_no_repository_or_no_ledger_is_no_moved_address_and_no_warning(self) -> None:
        warnings: list[str] = []
        self.assertIsNone(graph_pages.moved_addresses(None, self.index, self.served, warnings))
        self.assertIsNone(graph_pages.moved_addresses(self.top, self.index, self.served, warnings))
        self.assertEqual(warnings, [])

    def test_a_ledger_that_cannot_be_read_is_a_warning_never_a_failure(self) -> None:
        root = _checkout(self.top, _ROWS)
        (root / moved.RECEIPT).unlink()
        warnings: list[str] = []
        self.assertIsNone(graph_pages.moved_addresses(root, self.index, self.served, warnings))
        self.assertEqual(warnings, ["the project map keeps no moved address: there is no build/card-moves.json (the "
                                    "ledger check writes none when the ledger is invalid)"])


if __name__ == "__main__":
    unittest.main()
