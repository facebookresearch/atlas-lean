# State

A state for `N` observations: a number `n` and a parameter `(π, σ², c)` for `n + 1` clusters,
with weights `π : Fin (n + 1) → ℝ`, variances `σ² : Fin (n + 1) → ℝ` and centers
`c : Fin (n + 1) → Fin N` given as indices into the observations.
