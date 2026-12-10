# Existence and uniqueness of the `s`-dominator tree path

Let `G` be an `s`-`t` graph
(`G.IsSTGraph s t`: `s` is the unique source and `t` the unique sink of `G`, every vertex is
reachable from `s`, and every vertex reaches `t`), let `v` be a vertex and `L` a list of
vertices. Then `L` begins with `s`, ends with `v`, and lists each immediate `s`-dominator before
the vertex it immediately dominates (`G.IsSDomTreePath s v L`) if and only if
`L = G.sDomTreePath s v`.

## Sources

- F. Sena and A. I. Tomescu, "Fast and Flexible Flow Decompositions in General Graphs via Dominators", arXiv:2511.19153 (2025), Section 2.
