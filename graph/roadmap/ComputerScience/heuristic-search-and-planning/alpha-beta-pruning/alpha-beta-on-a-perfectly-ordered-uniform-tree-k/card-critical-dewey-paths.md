# Number of critical positions on one level

**Number of critical positions on one level** (the counting step in Knuth and Moore's
Corollary 1, 1975, p. 306, (13)). On level `d` of a uniform tree with branching factor `k`,
exactly `k ^ ⌈d / 2⌉ + k ^ ⌊d / 2⌋ - 1` positions are critical. For `k ≥ 1`,
`k ^ ⌈d / 2⌉` of them have the move `0` at every odd index, `k ^ ⌊d / 2⌋` have the move `0`
at every even index, and only `[0, …, 0]` has both. The subtraction is truncated, and the
identity also holds for `k = 0`. Together with `alphaBetaVisits_eq_critical` and
`alphaBetaVisits_leaves`, it gives the count `alphaBeta_leafCount_perfect` along Knuth and
Moore's route.
