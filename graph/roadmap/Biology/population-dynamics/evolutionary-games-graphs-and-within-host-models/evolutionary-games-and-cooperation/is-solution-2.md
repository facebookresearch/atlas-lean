# Per-strategy growth equations of the event-based focal-game model

**Per-strategy growth equations of the event-based focal-game model** (Argasinski and Broom
2018, Eq. (3)). `n : ℝ → ι → ℝ` gives the abundances `n_i(t)` of the strategies, and it solves
`n_i' = n_i [τ_F (V_i(q) (1 - n/K) - (1 - s_i(q))) + τ_B (W_B (1 - n/K) - d_B)]` on `[0, ∞)`: at
every `t ≥ 0` it has this derivative within `[0, ∞)` (one-sided at `t = 0`). Here
`n = ∑_i n_i` is the population size, `q_i = n_i / n` are the frequencies (the population shares
`populationShare (n t)`) and `V_i(q) = ∑_j q_j s_i(e_j) W_i(e_j)`; with `x / 0 = 0`, all frequencies
are `0` when `n = 0`, and `1 - n/K = 1` when `K = 0`. The per-capita rate of strategy `i` is the
focal-game rate `τ_F` times its fertility term `V_i(q) (1 - n/K)` minus its mortality term
`1 - s_i(q)`, plus the background rate `τ_B` times the background fertility term `W_B (1 - n/K)`
minus the background mortality term `d_B`.

## Sources

- K. Argasinski and M. Broom, Theory Biosci. 137 (2018) 33–50, Eqs (1)–(3).
