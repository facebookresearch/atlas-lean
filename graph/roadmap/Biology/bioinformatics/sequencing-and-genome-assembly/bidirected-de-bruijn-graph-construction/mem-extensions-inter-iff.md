# Extensions in `S` are the de Bruijn neighbours

Let `k ≥ 1`, let `S` be a set of
`k`-mers and `x ∈ S`. A word `y` is a one-character extension of `x` lying in `S` exactly when
`y` is an out-neighbour or an in-neighbour of `x` in the node-centric de Bruijn graph of `S`
(the base `CompactedDeBruijn.deBruijnAdj`, whose edges `u → v` have `u[2..] = v[..k-1]`).
