# Event rates of the population process

With `n k` cells of each type `k`, the event
`(k, e)` has rate `n k` times a per-cell rate: `d_k` for `e = 0` (death of a type-`k` cell),
`b_k (1 - μ_k)` for `e = 1` (division into two type-`k` cells), `b_k μ_k` for `e = 2` (division
into a type-`k` cell and a resistant cell of the same compartment) and `v` for `e = 3`
(migration of a type-`k` cell), where `μ_k = mutationProb P k`.

## Sources

- F. Fu, M. A. Nowak, S. Bonhoeffer, *Spatial heterogeneity in drug concentrations can facilitate the emergence of resistance to cancer therapy*, PLoS Comput. Biol. 11(3) (2015), e1004142, Materials and Methods, "Minimal model", and S1 Text, section "Analysis", the events before Eq. (2).
