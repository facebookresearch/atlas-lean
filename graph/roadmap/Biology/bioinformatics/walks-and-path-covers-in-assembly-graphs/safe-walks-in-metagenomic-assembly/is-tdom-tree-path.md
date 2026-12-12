# Path in the `t`-dominator tree

`G.IsTDomTreePath t v L` says that the list `L` begins
with `v`, ends with `t`, and that each entry of `L` after the first is the immediate
`t`-dominator of the entry before it. When every vertex of `G` reaches `t`, `L` runs from `v` up
to the root `t` in the `t`-dominator tree.

## Sources

- F. Sena and A. I. Tomescu, "Fast and Flexible Flow Decompositions in General Graphs via Dominators", arXiv:2511.19153 (2025), Section 2.
