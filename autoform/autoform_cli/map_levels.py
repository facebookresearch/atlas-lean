"""How wide each level of the project map is, read from the folder articles alone.

The project map (autoform_cli.ui.project_map) shows at most GROUP_LIMIT parts at one level: a part with more parts
directly below it shows them in generated groups, titled as pages of it, which render reports as ``map-overwide``.
``autoform audit`` and the graph batch's description list the same levels from the folder articles, without building
the map, which this module counts as the map lays its parts out.
"""

from __future__ import annotations

from collections.abc import Mapping

#: The most parts the map shows at one level.
GROUP_LIMIT = 30
#: A folder article with one of these navigations is no part of the map: the parts below it are the part's above it.
FLATTENED = frozenset({"collection", "transparent"})


def map_widths(parents: Mapping[str, str | None], navigation: Mapping[str, str | None]) -> dict[str, int]:
    """How many parts the map draws directly below each folder article that is a part of it, by its id.

    *parents* maps each folder article to the folder article that contains it (None for the root), and *navigation*
    gives each one's navigation. As the map lays them out, a folder article whose navigation is in FLATTENED is no part:
    the parts below it count for the part above it, at any depth. The root is not counted: the map groups its parts
    by their areas into regions first. Nor does this read what the map makes of areas below the root, or the source
    texts' parts that hold no results, which the map leaves out: it counts what the folder articles say."""
    below: dict[str, list[str]] = {}
    for node, parent in parents.items():
        if parent is not None:
            below.setdefault(parent, []).append(node)

    def parts_below(node: str) -> int:
        # Each folder once: parents read from a directory tree cannot cycle, but a mapping given here might.
        count, stack, seen = 0, list(below.get(node, ())), {node}
        while stack:
            child = stack.pop()
            if child in seen:
                continue
            seen.add(child)
            if navigation.get(child) in FLATTENED:
                stack.extend(below.get(child, ()))
            else:
                count += 1
        return count

    return {node: parts_below(node) for node, parent in parents.items()
            if parent is not None and navigation.get(node) not in FLATTENED}


def overwide(parents: Mapping[str, str | None], navigation: Mapping[str, str | None]) -> dict[str, int]:
    """The folder articles with more than GROUP_LIMIT parts directly below them (map_widths), with how many."""
    return {node: count for node, count in map_widths(parents, navigation).items() if count > GROUP_LIMIT}
