# Path insertion

Let `p : Fin m → V` list vertices of a digraph `G` (typically a directed
path) and let `x` be a vertex. If the number of indices `i` with `G.Adj (p i) x` plus the number of
indices `i` with `G.Adj x (p i)` is at least `m + 2`, then there is an index `i` with `i + 1 < m`
such that `G.Adj (p i) x` and `G.Adj x (p (i + 1))`, so `x` can be inserted between `p i` and
`p (i + 1)`.
