# Select Edge

Ford edge selection in `T`: the first edge in `allEdges` order whose
cumulative weight exceeds `u * (m - α)`, where `m` is the leaf count. For
uniform `u ∈ [0, 1]`, each pendant edge is chosen with probability
`(1 - α) / (m - α)` and each internal edge with probability `α / (m - α)`:
a tree with `m` leaves has `m` pendant and `m - 1` internal edges (the root
edge counts as internal), so the total weight is `m - α`.
