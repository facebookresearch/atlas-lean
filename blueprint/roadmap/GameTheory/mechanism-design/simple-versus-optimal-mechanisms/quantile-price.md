# Price at sale quantile `q`

`quantilePrice μ q = sSup {v | q ≤ acceptProb μ v}`, the real
supremum of the prices whose real-valued tail mass `acceptProb μ v = μ.real [v, ∞)` is at least
`q`. For a probability law these are the prices accepted with probability at least `q`. By the
convention for `sSup` in `ℝ` it is `0` when that set is empty or not bounded above; for instance
it is `0` for every `q ≤ 0`, where every price qualifies (`quantilePrice_eq_zero_of_nonpos`).
Properties for probability laws on `[0, ∞)`: `quantilePrice_nonneg`,
`le_acceptProb_quantilePrice`.
