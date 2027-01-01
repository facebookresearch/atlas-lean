"""Write the graph's published data from the Markdown vault: the whole-project map and the dependency catalog.

The vault stays the source of truth. ``autoform render`` writes a derived, data-only folder, which the website
(``web/``) reads as it is:

- ``dependencies/map/data/``: the whole-project map, a level at a time (``autoform-project-map/v1``,
  :mod:`~autoform_cli.ui.project_map`), with the old addresses the move ledger keeps (:mod:`~autoform_cli.moved`);
- ``dependencies/index.json``: the dependency catalog, every article with its status, place and route, and every
  typed dependency (``autoform-dag-search/v1``, :mod:`~autoform_cli.ui.site_index`);
- ``publication.json``: the folder's manifest, which marks it as render's own (``autoform-publication/v3``) and
  names the commit whose tree holds every Lean source render read (``git_ref``), when one does.

The book of MkDocs pages render once wrote is gone. Each article keeps the address the book gave it, its route,
which the catalog, the map and the move ledger name, and the book's reading order still orders the catalog and the
map's search (:mod:`~autoform_cli.ui.vault_pages`, :mod:`~autoform_cli.ui.book_order`). The user-facing rules are in
``autoform_cli/reference/runtime-and-publication.md``.
"""

from __future__ import annotations

import importlib.metadata
import json
import os
import re
from contextlib import nullcontext
from dataclasses import replace
from functools import cache
from pathlib import Path

from .. import status
from .._fs import is_within as _is_within
from .._fs import relative as _relative
from .._fs import resolve as _resolve
from .._fs import resolving_once
from .._repository import detect_ref, detect_repository_url, repository_top_level, verify_repository_snapshot
from ..coverage import CoverageSummary, load_coverage, validate_coverage_roles
from ..graph import SOURCES_DIR, UNREAD_FACTS, Graph, PublicationError, atlas_omissions
from .._tree_snapshot import TreeSnapshot
from ..lean import (
    IndexedSourceSnapshot,
    LeanSourceError,
    SourceIndex,
    declaration_names,
    index_failure_message,
    resolve_lean_root,
    snapshot_project_sources,
)
from ..markdown import blueprint_root, directory_path
from . import _page_pool, graph_pages
from .book_order import _card_positions, _reading_order, _reading_walk
from .capture import (
    _capture_blueprint,
    _captured_files,
    _files_left_out,
    _load_graph,
    _private_copy,
    _source_revision,
    _unpublished_folders,
)
from .page_links import _node_links
from .site_manifest import _write_publication_manifest
from .site_output import RenderReport, _destination_state, _publish, _recover_backup
from .vault_pages import _group_page, _publication


def publication_issues(graph: Graph, blueprint: Path, *, pool: bool | None = None) -> list[str]:
    """What ``autoform check`` reports about the vault's pages for ``graph``: the warnings
    :func:`~autoform_cli.ui.vault_pages._publication` gives, then the inputs render refuses to capture. ``pool``
    lets worker processes read the node pages, or not, as check's command line does; left out, the caller's setting
    holds.
    """

    # The root load_graph took, so every node's path lies below it.
    blueprint = blueprint_root(blueprint)
    try:
        # Capture leaves out the folders that say published: false, as render does.
        snapshot, unpublished_nodes = _capture_blueprint(blueprint)
    except PublicationError as exc:
        # Render refuses the same inputs, and says so as errors.
        return [f"{issue}; autoform render stops until this is fixed" for issue in exc.issues]
    # Render's graph lacks the articles in those folders, so it reads no page for them.
    graph = replace(
        graph, nodes={node_id: node for node_id, node in graph.nodes.items() if node_id not in unpublished_nodes}
    )
    with resolving_once(), nullcontext() if pool is None else _page_pool.allowed(pool):
        site = _publication(
            graph,
            blueprint,
            _captured_files(snapshot, blueprint),
            destination=blueprint,
            unpublished=_unpublished_folders(snapshot, blueprint),
        )
    return site.warnings


def render_site(
    blueprint_dir: str | Path,
    output_dir: str | Path,
    *,
    lean_root: str | Path | None = None,
    repository_url: str | None = None,
    ref: str | None = None,
) -> RenderReport:
    """Write the map's data, the catalog and the manifest of the Markdown blueprint into ``output_dir``.

    Authored Markdown remains the only graph authority. The blueprint and the Lean sources are each read once, and
    every route, order and status comes from those bytes. The output holds no timestamp and no machine-specific path,
    and it is built beside the folder it replaces and swapped in whole.

    With ``lean_root``, each statement's ``lean:`` names are looked up in that Lean project's own sources, and the
    report's ``unresolved`` names those that are not found once. The manifest's ``git_ref`` is the commit ``ref``
    names (else the checkout's, :func:`~autoform_cli._repository.detect_ref`) when its tree holds every Lean source
    render read, byte for byte, in a repository on the web (``repository_url``, else the one
    :func:`~autoform_cli._repository.detect_repository_url` finds); otherwise it is null, and the report says why.
    """
    blueprint = blueprint_root(blueprint_dir)
    requested_destination = Path(output_dir).expanduser()
    if requested_destination.name in {"", ".."}:  # the swap below would rename a working directory
        raise PublicationError(["output directory must name one ordinary directory"])
    if requested_destination.is_symlink():
        raise PublicationError(["refusing symlink output directory"])
    # Spelled as the blueprint is, so an output that holds it is refused below.
    destination = directory_path(requested_destination) or requested_destination.resolve()
    if (
        _is_within(destination, blueprint)
        or _is_within(blueprint, destination)
        or _reaches(destination, blueprint)
    ):
        raise PublicationError(
            ["blueprint and output directories must be disjoint; refusing destructive render"]
        )
    recovered = _recover_backup(destination)
    snapshot, unpublished_nodes = _capture_blueprint(blueprint)
    # The repository root, not the vault's parent: the move ledger is the repository's.
    try:
        repo_root = resolve_lean_root(lean_root) if lean_root is not None else blueprint.parent
    except LeanSourceError as error:
        raise PublicationError([index_failure_message(error)]) from error
    top_level = repository_top_level(repo_root) or repo_root
    # Everything below reads a private copy of the captured bytes. The copy keeps
    # the blueprint's place in the repository, so a path below the copy's root is
    # the repository path it had when render read the vault.
    relative = blueprint.relative_to(top_level) if _is_within(blueprint, top_level) else Path("blueprint")
    with _private_copy(snapshot, relative) as (copy_root, copy), resolving_once():
        graph = _load_graph(copy, blueprint)
        # Data built now would show these articles with none of their facts; a failed render keeps the last output.
        if unread := [warning for warning in graph.warnings if warning.startswith(UNREAD_FACTS)]:
            raise PublicationError([f"render writes no site that would show articles without their facts: {unread[0]}"])
        # Evidence in an unpublished folder below roadmap/ stops render, named as
        # such, as audit reports it; below sources/ or in templates/ it keeps its
        # text, as any link does.
        omitted = _unpublished_folders(snapshot, copy)
        below_roadmap = tuple(folder for folder in omitted if _relative(folder, copy).parts[:1] == ("roadmap",))
        coverage, coverage_issues = load_coverage(
            copy,
            unpublished=below_roadmap,
            accepted=_files_left_out(tuple(folder for folder in omitted if folder not in below_roadmap), copy, blueprint),
        )
        if coverage_issues:
            raise PublicationError(
                [
                    f"coverage contract line {issue.line}: {issue.reason}"
                    if issue.line
                    else f"coverage contract: {issue.reason}"
                    for issue in coverage_issues
                ]
            )
        if coverage is None:
            raise PublicationError(["coverage contract could not be loaded"])
        expected = _destination_state(destination)
        # Like every Lean capture, this one skips each folder holding a complete
        # publication.json: an output of render, or a replaced one kept as a backup.
        try:
            lean = snapshot_project_sources(repo_root, exclude_roots=(copy_root,))
        except OSError as error:
            raise PublicationError([index_failure_message(error)]) from error
        repository_url = repository_url if repository_url is not None else detect_repository_url(repo_root)
        ref = ref if ref is not None else detect_ref(repo_root)
        reasons: list[str] = []
        git_ref = (
            _verified_commit(repo_root, ref, lean, blueprint, snapshot, top_level, reasons)
            if repository_url and ref
            else None
        )
        source_revision = _source_revision(snapshot)
        report = _publish(
            destination,
            expected,
            lambda stage: _write_data(
                copy,
                stage,
                graph,
                coverage,
                lean.index,
                source_revision=source_revision,
                lean_source_revision=lean.revision,
                git_ref=git_ref,
                unpublished=omitted,
                unpublished_nodes=unpublished_nodes,
                files=_captured_files(snapshot, copy),
                moves_root=top_level,
            ),
        )
    report.warnings[:0] = recovered
    if repository_url and ref and git_ref is None:
        report.warnings.append(
            "publication.json names no commit (git_ref) because the captured inputs do not match one verified local "
            "Git commit" + (f": {reasons[0]}" if reasons else "")
        )
    return report


def _verified_commit(
    repo_root: Path,
    ref: str,
    lean: IndexedSourceSnapshot,
    blueprint: Path,
    snapshot: TreeSnapshot,
    top_level: Path,
    reasons: list[str],
) -> str | None:
    """The commit *ref* names, when its tree holds every Lean source render captured, byte for byte; with none
    captured, only when it holds the blueprint's captured files too, which a blueprint outside the repository's working
    tree never has. Never the requested ref itself. Otherwise None, with the first reason appended to *reasons*."""
    commit = verify_repository_snapshot(
        repo_root, ref, [(repo_root / path, data) for path, data in lean.source_files], reasons=reasons
    )
    if commit is None or lean.source_files:
        return commit
    if not _in_working_tree(blueprint, top_level):
        return None
    # The commit must hold sources/ only when render captured a file there.
    sources = any(name.startswith(f"{SOURCES_DIR}/") for name, _data in snapshot.files)
    verified = verify_repository_snapshot(
        repo_root,
        commit,
        [(blueprint / name, data) for name, data in snapshot.files],
        required_directories=[blueprint / SOURCES_DIR] if sources else [],
        reasons=reasons,
    )
    return commit if verified is not None else None


def _in_working_tree(path: Path, root: Path) -> bool:
    """Whether the repository at *root* can track *path*: below it, and not in a checkout nested there."""
    if not _is_within(path, root):
        return False
    while path != root:
        if (path / ".git").exists():  # a submodule or a separate clone
            return False
        path = path.parent
    return True


def _write_data(
    blueprint: Path,
    destination: Path,
    graph: Graph,
    coverage: CoverageSummary,
    index: SourceIndex,
    *,
    source_revision: str,
    lean_source_revision: str,
    git_ref: str | None = None,
    unpublished: tuple[Path, ...] = (),
    unpublished_nodes: frozenset[str] = frozenset(),
    files: dict[Path, bytes],
    moves_root: Path | None = None,
) -> RenderReport:
    """Write the data into *destination* from the private copy at *blueprint*. *moves_root* is the repository whose
    move ledger gives the map's moved addresses."""
    # Audit reports coverage-role issues and the atlas.json entries the loader
    # ignored. A valid contract still publishes with them, as it does with
    # MAPPED rows. An issue without a line already names the contract in its
    # reason, so it gets no prefix. Check accepts an entry naming an article in
    # an unpublished folder, so render does not warn about it either.
    warnings = [
        f"coverage contract line {issue.line}: {issue.reason}" if issue.line else issue.reason
        for issue in validate_coverage_roles(graph, coverage)
    ]
    warnings += (f"atlas.json: {omission}" for omission in atlas_omissions(graph, unpublished_nodes))
    site = _publication(graph, blueprint, files, destination=destination, unpublished=unpublished)
    warnings += site.warnings
    revisions = {"source_revision": source_revision, "lean_source_revision": lean_source_revision, "git_ref": git_ref}
    version, commit, source = autoform_revision()
    revisions["autoform"] = {"version": version or None, "commit": commit or None, "source": source or None}
    # Written first, so a Lean walk by a concurrent render skips this stage;
    # written again with the file inventory once every file exists.
    _write_publication_manifest(destination, graph, coverage=coverage, **revisions)

    group_pages = {group: destination / _group_page(group) for group in site.groups}
    # The book read its pages down the containment tree, each chapter's statements where its narrative places them.
    walk = [_resolve(page) for page in _reading_walk(blueprint, destination, graph)]
    order = _reading_order(
        graph, site.targets, walk, _card_positions(site.groups, group_pages, graph=graph, slots=site.slots)
    )
    # The book published a folder's own page there, as a chapter or as the folder's article.
    served = {page for page, anchor in site.targets.values() if not anchor} | set(group_pages.values())
    written = graph_pages.write_graph_data(
        graph,
        status.derive(graph),
        destination,
        node_links=lambda page, node_ids: _node_links(site.targets, page, node_ids),
        book_order=order,
        moves_root=moves_root,
        served=lambda folder: destination / "roadmap" / folder / "README.md" in served,
        warnings_out=warnings,
    )
    _write_publication_manifest(destination, graph, coverage=coverage, **revisions)
    return RenderReport(
        output_dir=destination,
        nodes=len(graph.nodes),
        files=len(written) + 1,
        unresolved=_unresolved(graph, site.groups, index),
        warnings=warnings,
    )


def _unresolved(graph: Graph, groups: dict[str, list[str]], index: SourceIndex) -> list[str]:
    """Each statement's ``lean:`` name the Lean sources do not declare once, as ``--require-declarations`` reads
    them: not found, or defined more than once."""
    unresolved: list[str] = []
    for node_ids in groups.values():
        for node_id in node_ids:
            for name in declaration_names(graph.nodes[node_id].lean or ""):
                if index.find(name) is not None:
                    continue
                if ambiguous := index.ambiguity(name):
                    unresolved.append(
                        f"declaration defined more than once in the Lean sources: {node_id}: {name} ({ambiguous})"
                    )
                else:
                    unresolved.append(f"declaration not found in the Lean sources: {node_id}: {name}")
    return unresolved


#: The repository ``publication.json`` names for autoform, as an install from Git records it: one on github.com only,
#: since the output publishes it, with no credential.
_GITHUB_SOURCE = re.compile(r"https://github\.com/[A-Za-z0-9._-]+/[A-Za-z0-9._-]+?(?:\.git)?")


@cache
def autoform_revision() -> tuple[str, str, str]:
    """The running autoform's version, then the commit and the repository it was installed from, each empty when
    nothing records it: the ``direct_url.json`` that pip and uv write for an install from Git, as `uv tool install`
    makes, while that install holds the code running. An install from a checkout records no commit."""

    try:
        distribution = importlib.metadata.distribution("autoform")
    except importlib.metadata.PackageNotFoundError:
        return "", "", ""
    try:
        recorded = json.loads(distribution.read_text("direct_url.json") or "null")
    except (ValueError, RecursionError):
        recorded = None
    vcs = recorded.get("vcs_info") if isinstance(recorded, dict) else None
    commit = vcs.get("commit_id") if isinstance(vcs, dict) and vcs.get("vcs") == "git" else None
    # Code run from another tree, through PYTHONPATH, is not this install's.
    if not (
        isinstance(commit, str)
        and re.fullmatch(r"[0-9a-f]{40}", commit.lower())
        and Path(distribution.locate_file("autoform_cli/ui/render.py")).resolve() == Path(__file__).resolve()
    ):
        return distribution.version, "", ""
    url = recorded.get("url")
    source = _GITHUB_SOURCE.fullmatch(url) if isinstance(url, str) else None
    return distribution.version, commit.lower(), f"{source[0].removesuffix('.git')}.git" if source else ""


def _reaches(path: Path, directory: Path) -> bool:
    """Whether *path* lies inside *directory* under another spelling.

    A case- or normalization-insensitive filesystem opens ``BLUEPRINT/site``
    inside ``blueprint`` although the two paths differ, so compare identities.
    """
    try:
        target = os.stat(directory)
    except OSError:
        return False
    for candidate in (path, *path.parents):
        try:
            metadata = os.stat(candidate)
        except OSError:
            continue
        if (metadata.st_dev, metadata.st_ino) == (target.st_dev, target.st_ino):
            return True
    return False


__all__ = [
    "RenderReport",
    "publication_issues",
    "render_site",
]
