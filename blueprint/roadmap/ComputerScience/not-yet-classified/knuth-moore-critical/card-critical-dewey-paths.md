# Knuth and Moore's Corollary 1, by counting critical positions

**Knuth and Moore's Corollary 1, by counting critical positions** (1975, p. 306, (13)). On
level `d` of a uniform tree with branching factor `k`, exactly `k ^ ⌈d / 2⌉ + k ^ ⌊d / 2⌋ - 1`
positions are critical: `k ^ ⌈d / 2⌉` of them have the move `0` at every odd index,
`k ^ ⌊d / 2⌋` have the move `0` at every even index, and for `k ≥ 1` only `[0, …, 0]` has both.
The subtraction is truncated, and the identity also holds for `k = 0`. Together with
`alphaBetaVisits_eq_critical` and `alphaBetaVisits_leaves`, it gives the count
`alphaBeta_leafCount_perfect` along Knuth and Moore's route.
