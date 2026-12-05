# Price at sale quantile `q`

The real supremum `sSup {v | q ≤ acceptProb μ v}` of the
prices accepted with probability at least `q`. By the convention for `sSup` in `ℝ` it is `0`
when that set is empty or not bounded above; for instance it is `0` for every `q ≤ 0`, where
every price qualifies. Properties for probability laws on `[0, ∞)`: `quantilePrice_nonneg`,
`le_acceptProb_quantilePrice`.
