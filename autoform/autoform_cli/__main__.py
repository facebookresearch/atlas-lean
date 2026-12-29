"""Command-line entry point of autoform, ATLAS-Lean's tool for contributors."""

from __future__ import annotations

import argparse
import importlib.metadata
import json
import os
import shlex
import signal
import sys
from collections.abc import Sequence
from pathlib import Path
from urllib.parse import unquote, urlsplit

from . import board, merges, picker, reviews, status, submissions, tasks
from ._repository import git
from .annotations import scan as scan_links
from .audit import audit_blueprint
from .graph import (
    SOURCES_DIR,
    Graph,
    GraphValidationError,
    PublicationError,
    _countable,
    _module_inventories,
    atlas_omissions,
    catalogs_without_ledger,
    informal_cycle_warnings,
    load_graph,
    pinned_list_omissions,
)
from .lean import (
    _name_prefix,
    declaration_names,
    index_failure_message,
    resolve_lean_root,
    snapshot_project_sources,
)
from .library.citations import library_citation_warnings
from .library.listing import indexed_packages
from .library.locate import LibraryError, WorkspaceError
from .library.search import LibraryResult, library_argument, search_with_libraries
from .markdown import local_target_issue
from .move import CLAIMS, MoveError, apply_move, plan_move
from .runtime import RuntimeProjectionError, projection_omissions, resolve_runtime_paths
from .search import SearchError, search_blueprint, statement_preview
from .status import DECLARATION_LABELS
from .work import WORK_SCHEMA, WorkError, list_nodes_to_expand, list_ready_work, work_context


class _Version(argparse.Action):
    """Print the version only when asked, since reading a checkout's commit runs git."""

    def __call__(
        self, parser: argparse.ArgumentParser, namespace: object, values: object, option: str | None = None
    ) -> None:
        try:
            version = importlib.metadata.version("autoform")
        except importlib.metadata.PackageNotFoundError:
            version = "unknown"
        commit = git(Path(__file__).resolve().parent.parent, "rev-parse", "--short=12", "HEAD")
        print(f"{parser.prog} {version} ({commit})" if commit else f"{parser.prog} {version}")
        parser.exit()


def main(argv: Sequence[str] | None = None) -> int:
    if os.name == "posix" and signal.getsignal(signal.SIGCHLD) == signal.SIG_IGN:
        # An ignored SIGCHLD, on Linux even one inherited across exec, has the kernel
        # reap every child, and Popen would report each exit status as 0. Autoform
        # waits for its own children.
        signal.signal(signal.SIGCHLD, signal.SIG_DFL)
    parser = argparse.ArgumentParser(
        prog="autoform",
        formatter_class=argparse.RawDescriptionHelpFormatter,
        description="ATLAS-Lean's tool for contributors: find, claim and hand in work, review pull requests and\n"
        "land them (maintainers), and check, search, move and render the graph in your clone.",
        epilog=f"Start with the docs, https://github.com/{picker.REPOSITORY}/blob/main/docs/README.md:\n"
        "each command's --help names its page.",
    )
    parser.add_argument(
        "--version", action=_Version, nargs=0, default=argparse.SUPPRESS, help="show the version and exit"
    )
    subparsers = parser.add_subparsers(dest="command", required=True)

    _add_task_parser(subparsers)
    submissions.add_parser(subparsers)
    reviews.add_parser(subparsers)
    board.add_parser(subparsers)
    merges.add_parser(subparsers)
    _add_check_parser(subparsers)
    _add_audit_parser(subparsers)
    _add_search_parser(subparsers)
    _add_move_parser(subparsers)
    _add_render_parser(subparsers)

    args = parser.parse_args(argv)
    # Spawn starts each page worker by importing the main module again. The
    # autoform script and python -m autoform_cli call main() under a __main__
    # guard; a script that hands main its arguments may not, and every worker
    # would run it again. A bare main() is taken for that guard: a script that
    # calls it unguarded would run its whole command again in each worker.
    args.page_workers = argv is None

    if hasattr(args, "handler"):
        # Every contributor command stops on a Failure, with its reason as the error, and writes nothing more.
        try:
            return args.handler(args)
        except picker.Failure as failure:
            print(f"error: {picker.shown(failure)}", file=sys.stderr)
            return 1
    if args.command == "check":
        return _check(args)
    if args.command == "audit":
        return _audit(args)
    if args.command == "search":
        return _search(args)
    if args.command == "move":
        return _move(args)
    if args.command == "render":
        return _render(args)
    return 2


def _byte_order_mark_warnings(graph: Graph) -> list[str]:
    """Name each article that starts with a byte-order mark, which hides frontmatter on its first line."""
    warnings = []
    for node in graph.nodes.values():
        try:
            with node.path.open("rb") as article:
                marked = article.read(3) == b"\xef\xbb\xbf"
        except OSError:
            continue
        if marked:
            warnings.append(
                f"{node.id}: starts with a byte-order mark, so frontmatter on its first line is read as text "
                "and its keys are ignored; remove the mark"
            )
    return warnings


def _source_link_issues(graph: Graph) -> tuple[list[str], list[str]]:
    """Name each ``## Sources`` link to a local path that is not a file in the blueprint, or is hidden.

    Returns the errors, then the warnings. CI gates on ``check``, not on
    ``audit``, and render publishes a missing or escaping target broken: a page
    a strict MkDocs build cannot find, or the link's text alone. Render omits
    hidden files, so a hidden target is refused too, unless it is a note under
    ``sources/`` that exists. Only a repository link reaches that note, which
    render writes once the verified commit holds it, so it is only warned
    about: it must be committed. A link whose text wraps across lines is only
    warned about too. Fragments and other schemes stay with ``audit``, whose
    anchor check renders each cited note.
    """
    rejected = {
        "source-not-found": "does not resolve to a file",
        "source-escapes-blueprint": "escapes the blueprint directory",
        "malformed-source-url": "is not a valid URL",
        "malformed-source-link": "contains an invalid path",
        "hidden-source-target": "names a hidden path, which render omits",
        "generated-source-target": "names a generated view, which render omits",
    }
    issues, warnings = [], []
    for node in graph.nodes.values():
        for target in (*node.sources, *node.wrapped_sources):
            located = target.partition("#")[0]
            issue = local_target_issue(node.path, located, graph.blueprint_dir, label="source")
            if issue is None or issue[0] not in rejected:
                continue
            code = issue[0]
            if code == "hidden-source-target":
                # A link that names a hidden note under sources/, and steps through no other
                # hidden folder on the way, only needs the note committed. No repository link
                # mends any other hidden link.
                written = unquote(urlsplit(located).path)
                inside = Path(os.path.normpath(node.path.parent.resolve() / written)).relative_to(graph.blueprint_dir)
                hidden = [part for part in Path(written).parts if part.startswith(".") and part != ".."]
                if inside.parts[:1] == (SOURCES_DIR,) and hidden == [p for p in inside.parts if p.startswith(".")]:
                    spelled = graph.blueprint_dir / inside
                    if os.path.isfile(spelled):
                        warnings.append(
                            f"{node.id}: source target names a hidden path, which only a repository link reaches, "
                            f"so it must be committed: {target!r}"
                        )
                        continue
                    code = "source-not-found"
            # Check did not read a wrapped link before, so it warns (#325).
            found = warnings if target in node.wrapped_sources else issues
            found.append(f"{node.id}: source target {rejected[code]}: {target!r}")
    return issues, warnings


def _formalizable_container_warnings(graph: Graph) -> list[str]:
    """Name each article that sets ``declaration`` and also contains articles.

    CI gates on ``check``, not on ``audit``, which reports these as
    ``formalizable-container``. Nothing counts or schedules a container's own
    declaration, yet its scope is drawn complete once its leaves are proved.
    The site still builds, so ``check`` warns rather than fails. The message
    names the move because deleting only ``declaration:`` silences both
    commands, and a container left with ``lean:`` and ``statement:`` is still
    drawn complete while its own proof is open.
    """
    containers = {node.parent for node in graph.nodes.values() if node.parent is not None}
    return [
        f"{node.id}: formalizable article has contained articles; declaration-sized articles must be leaves; "
        "move the declaration and its lean, statement and proof fields into a leaf article"
        for node in graph.nodes.values()
        if node.formalizable and node.id in containers
    ]


def _unknown_declaration_warnings(graph: Graph) -> list[str]:
    """Name each ``declaration`` command render has no caption for, once, with the articles that use it.

    Render captions such an article with the word as written, and audit, whose
    commands are among those render captions, does not check its Lean target's
    kind. A blank value is captioned "Node". A project may use one such word on
    purpose in many articles, so each word is one line. The site still builds,
    so ``check`` warns rather than fails.
    """
    articles: dict[str, list[str]] = {}
    for node in graph.nodes.values():
        command = status.declaration_command(node.declaration)
        if node.declaration is not None and command.casefold() not in DECLARATION_LABELS:
            articles.setdefault(command, []).append(node.id)
    warnings = []
    for command, ids in articles.items():
        shown = ", ".join(ids[:3]) + (", ..." if len(ids) > 3 else "")
        where = ids[0] if len(ids) == 1 else f"{len(ids)} articles: {shown}"
        caption = (
            f"declaration {command!r} has no caption, so render captions it as written"
            if command
            else 'declaration is blank, so render captions it "Node"'
        )
        warnings.append(
            f"{caption} and audit does not check its Lean target's kind, on {where}; use a command render "
            "captions, such as def, structure or theorem"
        )
    return warnings


#: How check ends the reason it gives for a name under one of the project's own types.
_GENERATED = "and record the name in the article's implementation note"


def _generated_name(index, name: str) -> str:
    """Why a name under one of the project's own structures or inductive types may not be found, or ""."""
    parent = index.find(_name_prefix(name)) if "." in name else None
    if parent is None or parent.keyword not in ("structure", "class", "inductive"):
        return ""
    kind = "an inductive type" if parent.keyword == "inductive" else f"a {parent.keyword}"
    # Lean defines no constant for a field inherited through a parent's projection.
    inherited = "" if parent.keyword == "inductive" else ", and no field it inherits"
    return (
        f"; {parent.name} is {kind} at {parent.path.as_posix()}:{parent.line}: the index reads no constructor, "
        f"recursor or other name Lean generates for it{inherited}, so put {parent.name} or another project "
        f"declaration in lean: {_GENERATED}, or check its spelling"
    )


def _add_check_parser(subparsers: argparse._SubParsersAction) -> None:
    check = subparsers.add_parser("check", help="validate a Markdown blueprint")
    check.add_argument("blueprint_dir")
    check.add_argument(
        "--lean-root",
        type=Path,
        help="Lean project to resolve 'lean:' declarations against (enables declaration checking)",
    )
    check.add_argument(
        "--no-site-warnings",
        action="store_true",
        help="leave the warnings about the site's pages to render, which reports them",
    )


def _check(args: argparse.Namespace) -> int:
    try:
        graph = load_graph(args.blueprint_dir, site_reading=True)
    except GraphValidationError as exc:
        for issue in exc.issues:
            print(f"error: {issue}")
        return 1
    source_issues, source_warnings = _source_link_issues(graph)
    if source_issues:
        for issue in source_issues:
            print(f"error: {issue}")
        return 1
    # Check looks each lean: name up and builds no permalink, so it scans only the
    # sources that could declare one and skips the Git work a linker does. One
    # capture serves the library citation check too.
    index = None
    if args.lean_root is not None:
        names = frozenset(name for node in graph.nodes.values() for name in declaration_names(node.lean or ""))
        try:
            root = resolve_lean_root(args.lean_root)
            snapshot = snapshot_project_sources(root, names=names)
            # The error for a name declared nowhere describes its parent, which a
            # source spelling none of the names may declare.
            parents = frozenset(_name_prefix(name) for name in names if not snapshot.index.occurrences(name))
            if parents:
                snapshot = snapshot_project_sources(root, names=names | parents)
        except OSError as error:
            print(f"error: {index_failure_message(error)}")
            return 1
        index = snapshot.index
        source_warnings += [
            _human_text(warning) for warning in library_citation_warnings(graph, args.lean_root, snapshot)
        ]

    # The book's hero counts the same targets and inventories.
    statuses = status.derive(graph)
    target_statuses = {node_id: statuses[node_id] for node_id in _countable(graph)}
    inventories = len(_module_inventories(graph))
    summary = " · ".join(
        f"{count} {state.label}" for state, count in status.summarize(target_statuses)
    )
    print(f"OK: {len(graph.nodes)} articles, {graph.edge_count} dependencies")
    if summary:
        print(f"    {summary}")
    if inventories:
        label = "module inventory" if inventories == 1 else "module inventories"
        print(f"    {inventories} {label}")

    if index is not None:
        missing = [
            f"{node.id}: declaration defined more than once in {args.lean_root}: {name} ({ambiguous})"
            if (ambiguous := index.ambiguity(name))
            else f"{node.id}: declaration not found in {args.lean_root}: {name}"
            + ("; a name Lean generates is not indexed and belongs in the catalog's ledger" if node.catalog else "")
            + ("" if node.catalog else _generated_name(index, name))
            for node in graph.nodes.values()
            for name in declaration_names(node.lean or "")
            if index.find(name) is None
        ]
        for issue in missing:
            print(f"error: {issue}")
        if any(": declaration not found in " in issue and _GENERATED not in issue for issue in missing):
            print(
                "note: check resolves lean: names only in the project's own Lean files, not in Mathlib or other "
                "dependencies under .lake; if a name is a shared library's declaration, record it in the article's "
                "implementation note instead"
            )
        if missing:
            return 1
        print(f"    {len(graph.lean_names())} declaration name(s) resolved in the Lean sources")
    for omission in projection_omissions(graph):
        print(f"warning: {omission}")
    for omission in atlas_omissions(graph):
        print(f"warning: atlas.json: {omission}")
    for subject, omission in pinned_list_omissions(graph):
        print(f"warning: {subject}: {omission}")
    for node_id in catalogs_without_ledger(graph):
        print(
            f"warning: {node_id}: module catalog links no declaration ledger under blueprint/sources/ from '## Sources'"
        )
    for warning in (
        _byte_order_mark_warnings(graph)
        + _formalizable_container_warnings(graph)
        + _unknown_declaration_warnings(graph)
        + list(graph.warnings)
        + [f"{node_id}: {warning}" for node_id, warning in graph.site_reading_warnings]
        + informal_cycle_warnings(graph)
        + source_warnings
        + scan_links(graph.blueprint_dir)
    ):
        print(f"warning: {warning}")
    # What the site would leave out or show as typed, and what would stop
    # render; none of it fails check. Render reports the same, so the flag
    # leaves all of it to render.
    if not args.no_site_warnings:
        from .ui.render import publication_issues

        issues = publication_issues(graph, Path(args.blueprint_dir), pool=args.page_workers)
        for warning in issues:
            print(f"warning: {warning}")
    return 0


def _add_audit_parser(subparsers: argparse._SubParsersAction) -> None:
    audit = subparsers.add_parser("audit", help="audit roadmap completeness and checked facts")
    audit.add_argument("blueprint_dir")
    audit.add_argument("--lean-root", type=Path, help="Lean project to resolve local targets against")
    audit.add_argument("--json", action="store_true", help="write stable machine-readable output")


def _audit(args: argparse.Namespace) -> int:
    result = audit_blueprint(args.blueprint_dir, lean_root=args.lean_root)
    if args.json:
        print(result.to_json())
    else:
        if result.clean:
            print("OK: roadmap audit passed")
        if result.coverage is not None:
            counts = result.coverage.counts
            print(
                "    coverage: "
                f"{counts['MAPPED']} mapped · "
                f"{counts['DECOMPOSED']} decomposed · "
                f"{counts['INVENTORIED']} inventoried · "
                f"{counts['DEFERRED']} deferred · "
                f"{counts['OUT']} out"
            )
        for finding in result.findings:
            print(f"error: {finding.article_path}: {finding.code}: {finding.reason}")
        for warning in result.warnings:
            print(f"warning: {warning.article_path}: {warning.code}: {warning.message}")
    return 0 if result.clean else 1


def _add_task_parser(subparsers: argparse._SubParsersAction) -> None:
    # `work` was this object's name until the contributor commands joined it; ci.yml still runs `work list` and
    # `work nodes`, so it stays an alias.
    task = subparsers.add_parser(
        "task", aliases=["work"], help="find, claim and release work; list the graph's tasks",
        description="Find, claim and release work; list the graph's tasks.\n\nDocs: docs/contributing/picking-work.md",
        formatter_class=argparse.RawDescriptionHelpFormatter,
    )
    actions = task.add_subparsers(dest="action", required=True)
    job_list = "\n\nDocs: docs/contributing/picking-work.md#the-job-list, autoform/autoform_cli/reference/work.md"
    raw = argparse.RawDescriptionHelpFormatter
    work_list = actions.add_parser("list", help="list ready formalization leaves", formatter_class=raw,
                                   description="List the ready formalization leaves." + job_list)
    work_list.add_argument(
        "target", nargs="?", default=".", help="project root or blueprint directory"
    )
    work_list.add_argument("--json", action="store_true", help="write stable machine-readable output")
    work_nodes = actions.add_parser("nodes", help="list the pages still to break down (not_ready)", formatter_class=raw,
                                    description="List the pages still to break down." + job_list)
    work_nodes.add_argument(
        "target", nargs="?", default=".", help="project root or blueprint directory"
    )
    work_nodes.add_argument("--json", action="store_true", help="write stable machine-readable output")
    work_context_parser = actions.add_parser(
        "context", help="show one article's phase, dependencies, sources, and claim target", formatter_class=raw,
        description="Show one article's phase, dependencies, sources and claim target." + job_list,
    )
    work_context_parser.add_argument("selector", help="path-derived node id or durable article_id")
    work_context_parser.add_argument(
        "target", nargs="?", default=".", help="project root or blueprint directory"
    )
    work_context_parser.add_argument(
        "--json", action="store_true", help="write stable machine-readable output"
    )
    for action in (work_list, work_nodes, work_context_parser):
        action.set_defaults(handler=_work)
    tasks.add_parsers(actions)


def _work(args: argparse.Namespace) -> int:
    # Only loading the roadmap can fail on the project's paths; printing the
    # result stays outside, so an output error is not reported as one.
    try:
        if args.action == "list":
            frontier = list_ready_work(args.target)
        elif args.action == "nodes":
            to_expand = list_nodes_to_expand(args.target)
        else:
            source_revision, item = work_context(args.target, args.selector)
    except (GraphValidationError, RuntimeProjectionError) as error:
        for issue in error.issues:
            print(f"error: {_human_text(issue)}", file=sys.stderr)
        return 2
    except WorkError as error:
        print(f"error: {_human_text(error)}", file=sys.stderr)
        return 2
    except (OSError, RuntimeError, ValueError):
        print("error: project or blueprint path cannot be read", file=sys.stderr)
        return 2

    if args.action == "list":
        if args.json:
            print(frontier.to_json())
            return 0
        if frontier.open_statements:
            print("Open statements: allowed (a statement may land with a sorry proof)")
        if not frontier.items:
            print("No ready formalization work.")
            return 0
        for item in frontier.items:
            durable = f" [{item.article_id}]" if item.article_id else ""
            print(_human_text(f"{item.phase}: {item.node_id}{durable} - {item.title}"))
            if item.assumes:
                print(_human_text("  assumes: " + ", ".join(item.assumes)))
            if item.revision:
                print("  revision: the statement was retracted")
        return 0

    if args.action == "nodes":
        if args.json:
            print(to_expand.to_json())
            return 0
        if not to_expand.items:
            print("No pages to break down.")
            return 0
        for node in to_expand.items:
            durable = f" [{node.article_id}]" if node.article_id else ""
            print(_human_text(f"expand: {node.node_id}{durable} - {node.title}"))
        return 0

    if args.json:
        print(
            json.dumps(
                {
                    "schema": WORK_SCHEMA,
                    "source_revision": source_revision,
                    "item": item.as_dict(),
                },
                sort_keys=True,
                separators=(",", ":"),
            )
        )
        return 0
    if item.phase:
        phase = item.phase
    elif item.blockers:
        phase = "not ready"
    else:
        phase = "none (already formalized)"
    print(_human_text(f"{item.title} ({item.node_id})"))
    print(f"State: {item.state}")
    print(f"Phase: {phase}")
    if item.revision:
        print("Revision: the statement was retracted")
    if item.open_statements:
        print("Open statements: allowed")
        if item.assumes:
            print(_human_text("Assumes: " + ", ".join(item.assumes)))
    print(_human_text(f"Claim target: {item.claim_target}"))
    if item.blockers:
        print(_human_text("Blocked by: " + ", ".join(item.blockers)))
    print(_human_text(f"Article: {item.article_path}"))
    print(f"Article revision: {item.article_revision or 'unknown'}")
    print(f"Graph source revision: {source_revision}")
    if item.dependencies:
        print(_human_text("Dependencies: " + ", ".join(item.dependencies)))
    if item.source_targets:
        print(_human_text("Sources: " + ", ".join(item.source_targets)))
    for target in item.lean_targets:
        print(_human_text(f"Lean: {target.declaration}"))
    return 0


def _add_search_parser(subparsers: argparse._SubParsersAction) -> None:
    search = subparsers.add_parser(
        "search", help="find articles by title, Lean name, or statement text before adding one"
    )
    search.add_argument("target", help="project root or blueprint directory")
    search.add_argument(
        "query",
        help="one quoted argument; every word, with filler such as 'of' dropped and common endings cut, "
        "must occur in an article's title, Lean name, path, or statement, or in a containing article's title; "
        "put -- before one starting with -",
    )
    search.add_argument("--lean-root", type=Path, help="resolve local Lean declaration targets")
    search.add_argument(
        "--limit",
        type=int,
        default=20,
        metavar="N",
        help="show at most N hits from the blueprint and from each --library (default 20)",
    )
    search.add_argument(
        "--library",
        action="append",
        default=[],
        dest="libraries",
        type=_library_argument,
        metavar="NAME[=INDEX]",
        help="also search the index a locked Lake package publishes (repeatable); needs --lean-root. "
        "INDEX reads the index from a file instead of the package's checkout",
    )
    search.add_argument("--json", action="store_true", help="write stable machine-readable output")


def _search(args: argparse.Namespace) -> int:
    # Only reading the blueprint and the libraries can fail on the project's
    # paths; printing the result stays outside, so an output error is not
    # reported as one.
    options = {"lean_root": args.lean_root, "limit": args.limit}
    libraries: tuple[LibraryResult, ...] = ()
    try:
        if args.libraries:
            combined = search_with_libraries(args.target, args.query, libraries=args.libraries, **options)
            result, libraries = combined.blueprint, combined.libraries
        else:
            combined = None
            result = search_blueprint(args.target, args.query, **options)
    except (GraphValidationError, RuntimeProjectionError) as error:
        for issue in error.issues:
            print(f"error: {_human_text(issue)}", file=sys.stderr)
        return 2
    except (SearchError, WorkspaceError) as error:
        print(f"error: {_human_text(error)}", file=sys.stderr)
        return 2
    except (OSError, RuntimeError, ValueError):
        print("error: project, blueprint, or Lean root path cannot be read", file=sys.stderr)
        return 2

    # A library that cannot be verified warns rather than withholding the other hits (#325).
    refused = () if combined is None else combined.refused
    notes = [_human_text(f"warning: library {name}: {why}") for name, why in refused]
    note = None if args.libraries else _unsearched_library_note(args.target, args.lean_root)
    if note:
        notes.append(note)
    if args.json:
        print(result.to_json() if combined is None else combined.to_json())
        for note in notes:
            print(note, file=sys.stderr)
        return 0
    # Every count comes first, and each hit's statement on its first line, so output cut short still shows them.
    if result.hits:
        print(f"{len(result.hits)} of {result.total_matches} matching article(s) shown.")
    else:
        print("No matching articles.")
    for library in libraries:
        if library.hits:
            shown = f"{len(library.hits)} of {library.total_matches} matching declaration(s) shown."
            print(_human_text(f"Library {library.name}: {shown}"))
        else:
            print(_human_text(f"Library {library.name}: no matching declarations."))
    for hit in result.hits:
        durable = f" [{hit.article_id}]" if hit.article_id else ""
        preview = statement_preview(hit)
        statement = f": {preview}" if preview else ""
        print(_human_text(f"{hit.title} ({hit.node_id}){durable}{statement}"))
        summary = [
            hit.declaration or "no declaration",
            hit.state,
            f"used by {hit.used_by_count}",
        ]
        if hit.shared_title:
            summary.append("title shared with another article")
        print(_human_text("  " + ", ".join(summary)))
        for target in hit.lean_targets:
            location = f" ({target.source_file}:{target.line})" if target.source_file else ""
            print(_human_text(f"  Lean: {target.declaration}{location}"))
        if hit.mathlib_declarations:
            print(_human_text("  Mathlib: " + ", ".join(hit.mathlib_declarations)))
        print("  Matched: " + ", ".join(hit.matched_fields))
    for library in libraries:
        _print_library(library)
    if notes:
        sys.stdout.flush()
        for note in notes:
            print(note, file=sys.stderr)
    return 0


def _unsearched_library_note(target: str, lean_root: str | None) -> str | None:
    """Name the locked packages that publish an index a blueprint-only search skipped.

    An empty blueprint answers every query with no match, which reads as "this
    result is new" although a library the project depends on may prove it.
    The note is best effort: any failure to read the project leaves it out.
    """

    # Only the searched project's own root: an enclosing Lake project is not one it depends on.
    try:
        root = Path(lean_root) if lean_root else resolve_runtime_paths(target).project_root
        if not (root / "lake-manifest.json").is_file():
            return None
        names = indexed_packages(root)
    except (LibraryError, RuntimeProjectionError, WorkspaceError, OSError, ValueError):
        return None
    if not names:
        return None
    listed = " and ".join(names)
    flags = " ".join(f"--library {_shell_quote_one_line(name)}" for name in names)
    verb, pronoun = ("publishes a search index", "it") if len(names) == 1 else ("publish search indexes", "them")
    return _human_text(
        f"note: {listed} {verb} this search did not read; search {pronoun} too with "
        f"--lean-root {_shell_quote_one_line(str(root))} {flags}"
    )


def _print_library(library: LibraryResult) -> None:
    print(_human_text(f"Library {library.name} @ {library.revision[:12]}"))
    for difference in library.differences:
        what = difference.what if difference.name is None else difference.name
        if difference.project is None:
            held = (
                "the project has no lean-toolchain"
                if difference.name is None
                else "the project locks no revision of it"
            )
        else:
            held = f"project: {difference.project}"
        print(_human_text(f"  differs: {what} {difference.library} ({held})"))
    for hit in library.hits:
        declaration = hit.declaration
        heading = f"{declaration.name} ({declaration.kind}, {declaration.status})"
        signature = _one_line(declaration.signature)
        print(_human_text(f"{heading}: {signature}" if signature else heading))
        print(_human_text(f"  {hit.source_file}:{declaration.line}"))
        if hit.import_line is not None:
            print(_human_text(f"  {hit.import_line}"))
        if declaration.docstring:
            print(_human_text(f"  Docstring: {_one_line(declaration.docstring)}"))
        print("  Matched: " + ", ".join(hit.matched_fields))


def _one_line(text: str) -> str:
    """Cut library text to what fits one report line; the JSON output carries it whole."""

    text = " ".join(text.split())
    return text if len(text) <= 200 else text[:197].rstrip() + "..."


def _library_argument(value: str):
    try:
        return library_argument(value)
    except ValueError as error:
        raise argparse.ArgumentTypeError(str(error)) from None


def _human_text(value: object) -> str:
    """Escape nonprintable characters so project files cannot forge report lines."""

    return "".join(
        character if character.isprintable() else character.encode("unicode_escape").decode("ascii")
        for character in str(value)
    )


def _shell_quote_one_line(value: str) -> str:
    """Quote one filesystem argument without letting it forge another line.

    Ordinary printable paths use the standard shell spelling. POSIX project
    creation can also accept control bytes in filenames; Bash and Zsh ANSI-C
    quoting keeps those paths executable while spelling every byte on one line.
    """

    if all(character.isprintable() and character not in "\r\n" for character in value):
        return shlex.quote(value)
    pieces: list[str] = []
    for byte in os.fsencode(value):
        if byte == 0x27:
            pieces.append("\\'")
        elif byte == 0x5C:
            pieces.append("\\\\")
        elif 0x20 <= byte <= 0x7E:
            pieces.append(chr(byte))
        else:
            pieces.append(f"\\x{byte:02x}")
    return "$'" + "".join(pieces) + "'"


def _add_move_parser(subparsers: argparse._SubParsersAction) -> None:
    move = subparsers.add_parser(
        "move", help="rename an article and every link and annotation that names it by its path, all or none"
    )
    move.add_argument("blueprint_dir")
    move.add_argument("old", metavar="OLD", help="the article's path; a folder article is its folder's README.md")
    move.add_argument("new", metavar="NEW", help="its new path; a folder article moves its whole folder")
    move.add_argument("--dry-run", action="store_true", help="print what would change and write nothing")
    move.add_argument("--json", action="store_true", help="write stable machine-readable output")
    move.add_argument(
        "--claims",
        metavar="DIR_OR_URL",
        default=CLAIMS,
        help="where claims-public.json.gz is (default the branch public-claims)",
    )
    move.add_argument(
        "--allow-claimed",
        action="store_true",
        help="move even what claims-public.json.gz lists as claimed: for the claim's holder, or a maintainer",
    )


def _move(args: argparse.Namespace) -> int:
    interrupted = False
    try:
        plan = plan_move(args.blueprint_dir, args.old, args.new, claims=args.claims, allow_claimed=args.allow_claimed)
        if not args.dry_run:
            interrupted = apply_move(plan).interrupted
    except MoveError as error:
        for issue in error.issues:
            print(f"error: {issue}", file=sys.stderr)
        for name in error.left:
            print(f"error: could not restore {name}", file=sys.stderr)
        return 2
    except GraphValidationError as error:
        for issue in error.issues:
            print(f"error: {issue}", file=sys.stderr)
        return 2
    except KeyboardInterrupt as interrupt:
        # A stopped move notes on the interrupt whether it restored every file.
        for note in getattr(interrupt, "__notes__", ()):
            print(f"error: {note}", file=sys.stderr)
        return 130
    for warning in plan.warnings:
        print(f"warning: {warning}", file=sys.stderr)
    if args.json:
        print(plan.to_json(dry_run=args.dry_run))
    else:
        print(f"{'would move' if args.dry_run else 'moved'} {plan.old} to {plan.new}")
        for old, new in plan.renamed:
            print(f"  {old} -> {new}")
        for name in plan.edited:
            print(f"  {name}: references rewritten")
        print(f"claims: {plan.claims}")
    if interrupted:
        print("error: interrupted while removing the folders the move emptied; some may remain", file=sys.stderr)
        return 130
    return 0


def _add_render_parser(subparsers: argparse._SubParsersAction) -> None:
    render = subparsers.add_parser("render", help="build the publishable blueprint")
    render.add_argument("blueprint_dir")
    render.add_argument("-o", "--output", default="site-src", help="output directory")
    render.add_argument("--lean-root", type=Path, help="Lean project to link code from")
    render.add_argument("--repository-url", help="project URL, e.g. https://github.com/owner/repo")
    render.add_argument(
        "--ref",
        help="commit or branch to link; code links appear only if its local commit holds "
        "the captured Lean sources, and links into the blueprint only if it also holds the blueprint",
    )
    render.add_argument(
        "--require-declarations",
        action="store_true",
        help="fail when a 'lean:' declaration is not found in the Lean sources, is defined more than once in them, "
        "or cannot be looked up because the sources cannot be read",
    )
    render.add_argument(
        "--ileans",
        type=Path,
        metavar="DIR",
        help="a Lean build's lib/lean directory, such as .lake/build/lib/lean, whose .ilean files say which "
        "declaration each name in a statement's Lean means, so it links exactly that",
    )


def _render(args: argparse.Namespace) -> int:
    from .ui._page_pool import allowed
    from .ui.render import render_site

    try:
        with allowed(args.page_workers):
            report = render_site(
                args.blueprint_dir,
                args.output,
                lean_root=args.lean_root,
                repository_url=args.repository_url,
                ref=args.ref,
                ileans=args.ileans,
            )
    except (GraphValidationError, PublicationError) as exc:
        for issue in exc.issues:
            print(f"error: {issue}")
        return 1

    print(f"{report.output_dir}: {report.pages} pages, {report.nodes} nodes, {report.linked} code links")
    for issue in (*report.unresolved, *report.warnings):
        print(f"warning: {issue}")
    if report.unresolved and args.require_declarations:
        return 1
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
