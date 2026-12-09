# Frequency field of the event-based focal-game model

**Frequency field of the event-based focal-game model** (Argasinski and Broom 2018,
Eq. (6)). At the population size `N` and the frequencies `q` it is
`(1 - N/K) F(q) + G(q)` (with `x / 0 = 0`, so `1 - N/K = 1` when `K = 0`), where `F` is the
replicator field (`replicatorField`) of the trade-off matrix `A` with entries
`A_{ij} = s_i(e_j) W_i(e_j)`, so that `F_i(q) = q_i ((A q)_i - q · A q)`, and
`G_i(q) = q_i (s_i(q) - ∑_j q_j s_j(q))`. With
`V_i(q) = (A q)_i = ∑_j q_j s_i(e_j) W_i(e_j)`, its coordinates are
`q_i [(V_i(q) - ∑_j q_j V_j(q)) (1 - N/K) + s_i(q) - ∑_j q_j s_j(q)]`.

## Sources

- K. Argasinski and M. Broom, Theory Biosci. 137 (2018) 33–50, Eq. (6).
