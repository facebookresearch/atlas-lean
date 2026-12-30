from __future__ import annotations

import argparse
import contextlib
import io
import json
import re
import shlex
import shutil
import subprocess
import tomllib
from pathlib import Path
from urllib.parse import unquote

import pytest

from autoform_cli.graph import load_graph
from autoform_cli.markdown import markdown_anchors, markdown_links
from autoform_cli.ui.render import render_site
from autoform_cli.status import derive


_EXAMPLE = Path("tests/fixtures/cabannes-thesis-project")


def _cli_reference(repo_root: Path) -> list[Path]:
    """The CLI reference: autoform_cli/README.md and its contract pages in autoform_cli/reference/."""
    return [repo_root / "autoform_cli/README.md", *sorted((repo_root / "autoform_cli/reference").glob("*.md"))]


def test_the_example_is_the_partial_thesis_slice_its_readme_describes(repo_root: Path) -> None:
    """The example's README says what is proved, what waits on what, and the releases it pins."""
    example = repo_root / _EXAMPLE
    graph = load_graph(example / "blueprint")

    # The example exercises two real book chapters and an honest cross-chapter
    # boundary: the reusable support result is proved, while the stronger
    # source theorem remains planned and the infimum result is ready to state.
    statuses = derive(graph)
    assert statuses["infimum-loss/theorems/supervision-recovery"].key == "planned"
    assert statuses["infimum-loss/theorems/infimum-loss"].key == "can_state"
    assert statuses["infimum-loss/definitions/eligibility"].key == "fully_proved"
    assert statuses["infimum-loss/theorems/supervision-non-ambiguous"].key == "fully_proved"
    recovery = graph.nodes["infimum-loss/theorems/supervision-recovery"]
    assert recovery.statement_dependencies == (
        "infimum-loss/theorems/infimum-loss",
        "full-supervision/definitions/full-supervision",
    )
    assert recovery.proof_dependencies == (
        "infimum-loss/theorems/non-ambiguity-determinism",
        "infimum-loss/theorems/supervision-non-ambiguous",
    )

    toolchain = (example / "lean-toolchain").read_text(encoding="utf-8").strip()
    lakefile = tomllib.loads((example / "lakefile.toml").read_text(encoding="utf-8"))
    manifest = json.loads((example / "lake-manifest.json").read_text(encoding="utf-8"))
    assert toolchain == "leanprover/lean4:v4.32.2"
    requirements = {entry["name"]: entry for entry in lakefile["require"]}
    packages = {entry["name"]: entry for entry in manifest["packages"]}
    assert requirements["mathlib"]["rev"] == "v4.32.2"
    assert requirements["repl"]["rev"] == packages["repl"]["inputRev"]
    assert packages["repl"]["rev"] == requirements["repl"]["rev"]
    assert lakefile["lean_lib"][0]["srcDir"] == "src"


def test_the_example_renders_whole(repo_root: Path, tmp_path: Path) -> None:
    """The example renders whole: every declaration resolves, the catalog lists every article, and the publication
    record names no path of the machine that rendered it. tests/ui checks what render writes."""
    example = tmp_path / "consumer-project"
    shutil.copytree(repo_root / _EXAMPLE, example)
    site = tmp_path / "site-src"

    report = render_site(example / "blueprint", site, lean_root=example)

    assert report.unresolved == []
    assert str(example) not in (site / "publication.json").read_text(encoding="utf-8")
    catalog = json.loads((site / "dependencies/index.json").read_text(encoding="utf-8"))
    assert {node["id"] for node in catalog["nodes"]} == set(load_graph(example / "blueprint").nodes)


def _tracked_markdown(repo_root: Path) -> list[Path]:
    listed = subprocess.run(["git", "ls-files", "*.md"], cwd=repo_root, capture_output=True, text=True, check=True)
    return [repo_root / name for name in listed.stdout.splitlines()]


def _shipped_code(repo_root: Path) -> str:
    paths = [path for folder in ("autoform_cli",) for path in sorted((repo_root / folder).rglob("*.py"))]
    return "\n".join(path.read_text(encoding="utf-8") for path in paths)


def test_markdown_links_and_anchors_resolve(repo_root: Path) -> None:
    """Every relative link, #anchor, and `scripts/` path in tracked Markdown lands on something."""
    broken, checked = [], 0
    for page in _tracked_markdown(repo_root):
        where = page.relative_to(repo_root).as_posix()
        text = page.read_text(encoding="utf-8")
        base = repo_root if where.startswith("changelog.d/") else page.parent  # fragments link as CHANGELOG.md does
        for line, _, target, _ in markdown_links(text):
            if re.match(r"[a-z][a-z0-9+.-]*:|/", target):
                continue
            checked += 1
            relative, _, fragment = target.partition("#")
            linked = (base / unquote(relative)).resolve() if relative else page
            if not linked.exists() or (
                fragment and linked.suffix == ".md" and fragment not in markdown_anchors(linked)
            ):
                broken.append(f"{where}:{line}: {target}")
        for helper in re.findall(r"(?<![\w/.-])scripts/[\w./-]*\w", text):
            if not (repo_root / helper).is_file():
                broken.append(f"{where}: {helper}")
    assert checked > 50  # the link extraction still finds the docs' links
    assert not broken, broken


class _Parser(Exception):
    """Carries the parser out of `main`, which builds it inline."""


def _sample(word: str) -> str:
    """A value the parser accepts where the docs show a placeholder."""
    word = word.split("|")[0]  # `--skill setup|roadmap|formalize` lists the choices
    if word == "<SKILL>":
        return "formalize"
    if re.fullmatch(r"<[^>]+>|\$\w+|[A-Z][A-Z_]+", word):  # <PROJECT>, "$TARGET", SELECTOR
        return "1"
    return re.sub(r"<[^>]+>", "x", word)  # <PROJECT>/blueprint


def _documented_commands(text: str) -> list[tuple[str, bool]]:
    """The arguments of each `autoform ...` in ``text``, and whether a fence holds it."""
    fence = re.compile(r"^ *```[^\n]*\n(.*?)^ *```", re.DOTALL | re.MULTILINE)
    lines = [(line, True) for block in fence.findall(text) for line in block.replace("\\\n", " ").splitlines()]
    lines += [(code, False) for code in re.findall(r"`([^`]*\bautoform [^`]*)`", " ".join(fence.sub("", text).split()))]
    # `autoform 0.5.0 (...)` is what --version prints, not a command.
    command = re.compile(r"(?:^|[\s\"'])autoform (?!\d)(.*)")
    return [(found[1], fenced) for line, fenced in lines if (found := command.search(line))]


def test_documented_autoform_commands_parse(repo_root: Path, monkeypatch: pytest.MonkeyPatch) -> None:
    """Every `autoform ...` in the CLI reference parses with the real parser.

    Placeholders take sample values, and a synopsis's optional brackets are
    dropped. Inline code that gives a command and only its options, such as
    `autoform check --lean-root`, refers to that command: its verbs and options
    must exist.
    """
    from autoform_cli.__main__ import main

    def built(parser, *args, **kwargs):
        raise _Parser(parser)

    def refuse(parser, message):
        raise ValueError(message)

    with monkeypatch.context() as patch:
        patch.setattr(argparse.ArgumentParser, "parse_args", built)
        with pytest.raises(_Parser) as captured:
            main([])
    parser = captured.value.args[0]
    monkeypatch.setattr(argparse.ArgumentParser, "error", refuse)

    def commands(node):
        return next((a.choices for a in node._actions if isinstance(a, argparse._SubParsersAction)), {})

    failures, checked = [], 0
    reference = _cli_reference(repo_root)
    documented: set[tuple[str, ...]] = set()
    for page in reference:
        for command, fenced in _documented_commands(page.read_text(encoding="utf-8")):
            where, checked = f"{page.relative_to(repo_root)}: autoform {command}", checked + 1
            words = shlex.split(re.sub(r"[\[\]]", "", command), comments=True)
            words = words[: next((i for i, word in enumerate(words) if word in {"<", ">", "|", "&&"}), None)]
            leaf, rest = parser, [_sample(word) for word in words]
            while rest and rest[0] in commands(leaf):
                leaf, rest = commands(leaf)[rest[0]], rest[1:]
            if not fenced and all(word.startswith("-") for word in rest):
                options = leaf._option_string_actions
                failures += [f"{where}: unknown {w}" for w in rest if w.split("=")[0] not in options]
                continue
            if fenced and page in reference:
                documented.add(tuple(words[: len(words) - len(rest)]))
            argv = [_sample(word) for word in words]
            # A placeholder after an option with fixed choices, such as `--module-scope SCOPE`, takes the first one.
            for i, word in enumerate(words[:-1]):
                action = leaf._option_string_actions.get(word)
                if action is not None and action.choices and argv[i + 1] != words[i + 1]:
                    argv[i + 1] = next(iter(action.choices))
            try:
                with contextlib.redirect_stdout(io.StringIO()), contextlib.suppress(SystemExit):  # `--help` exits 0
                    parser.parse_args(argv)
            except ValueError as error:
                failures.append(f"{where}: {error}")
    assert checked > 20
    # The extraction still finds the reference's own synopses of the main commands.
    assert {("check",), ("audit",), ("render",), ("search",)} <= documented
    assert not failures, failures


#: Schemas Autoform no longer writes. Only the changelog and its fragments, which record their removal, may name them.
_RETIRED_SCHEMAS = {
    "autoform-live/v1": "the dashboard's claim overlay, removed in 0.8.0",
}


def test_documented_schema_ids_exist_in_code(repo_root: Path) -> None:
    code = _shipped_code(repo_root)
    named = [
        (page.relative_to(repo_root), schema)
        for page in _tracked_markdown(repo_root)
        for schema in re.findall(r"\bautoform-[a-z0-9-]+/v\d+\b", page.read_text(encoding="utf-8"))
    ]
    assert len({schema for _, schema in named}) >= 10  # the extraction still finds the docs' schema ids
    missing = [
        f"{where}: {schema}"
        for where, schema in named
        if schema not in code and not (schema in _RETIRED_SCHEMAS and where.parts[0] in ("CHANGELOG.md", "changelog.d"))
    ]
    assert not missing, missing
