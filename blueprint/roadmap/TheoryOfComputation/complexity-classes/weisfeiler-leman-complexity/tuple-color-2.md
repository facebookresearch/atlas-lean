# `k`-dimensional Weisfeiler–Leman tuple coloring

At round `0` a `k`-tuple `v` of
vertices of `G` gets the pair of tables `(i, j) ↦ (v i = v j)` and
`(i, j) ↦ (v i is adjacent to v j)`. At round `s + 1` it gets its round-`s` color together
with the multiset, over all vertices `z`, of the whole vector
`i ↦ (round-s color of v with its i-th entry replaced by z)`.
