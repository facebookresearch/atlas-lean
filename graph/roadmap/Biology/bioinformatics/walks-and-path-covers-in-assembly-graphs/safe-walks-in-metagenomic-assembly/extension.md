# Extension of a vertex

`G.extension s t v` is the list
`G.sDomTreePath s v ++ (G.tDomTreePath t v).tail`. When every vertex of `G` is reachable from
`s` and reaches `t`, it is the path from `s` down to `v` in the `s`-dominator tree followed by
the path from `v` up to `t` in the `t`-dominator tree without its first entry, as the source's
concatenation of sequences writes a shared vertex once.

## Sources

- F. Sena and A. I. Tomescu, "Fast and Flexible Flow Decompositions in General Graphs via Dominators", arXiv:2511.19153 (2025), Section 2.
