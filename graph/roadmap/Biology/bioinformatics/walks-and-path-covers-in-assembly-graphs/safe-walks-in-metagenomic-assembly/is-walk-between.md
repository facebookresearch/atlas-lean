# Walk between two vertices

`G.IsWalkBetween u v w` says that the list `w` of vertices
begins with `u`, ends with `v`, and that every two consecutive entries `a, b` of `w` satisfy
`G.Adj a b`. Vertices and arcs may repeat. The one-entry list `[u]` is the walk of length zero
from `u` to `u`, and the empty list has no first entry, so it is no walk.

## Sources

- F. Sena and A. I. Tomescu, "Fast and Flexible Flow Decompositions in General Graphs via Dominators", arXiv:2511.19153 (2025), Section 2.
