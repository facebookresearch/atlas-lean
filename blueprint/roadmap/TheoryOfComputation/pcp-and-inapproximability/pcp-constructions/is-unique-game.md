# Unique games

A unique game with `n` labels on `V` vertices is a list of
edges, each an ordered pair `(u, v)` of endpoint indices (the graph is
directed) together with a permutation list `p` of length `n` whose entries are
below `n`: `p` lists the images `π_e(0), …, π_e(n - 1)` of the bijection
`π_e : [n] → [n]` on that edge, so being a permutation list (length `n`,
pairwise distinct entries below `n`) says exactly that `π_e` is a bijection.
The label set `[n]` is `Fin n`.
