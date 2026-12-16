# `s`-`t` graph

`G.IsSTGraph s t` says that `s` is the unique source of `G` (no arc
enters `s`, and every vertex that no arc enters is `s`), that `t` is the unique sink of `G` (no
arc leaves `t`, and every vertex that no arc leaves is `t`), that every vertex is reachable from
`s`, and that every vertex reaches `t`, reachability being `Relation.ReflTransGen G.Adj`. As a
`Digraph`, `G` has no parallel arcs and may have self-loops and cycles.

## Sources

- F. Sena and A. I. Tomescu, "Fast and Flexible Flow Decompositions in General Graphs via Dominators", arXiv:2511.19153 (2025), Section 2 (`s`-`t` graphs, and dominator trees with the same vertex set as `G`).
