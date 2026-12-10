# Solutions of the stochastic Lotka–Volterra food chain, in logarithmic form

`X t x ω` is the state at time `t` from `x`. The model is `dX_k = X_k (μ_k(X) dt + dE_k)`,
`E_k = ∑ l, Γ l k * B_l`, with `μ_0(y) = r_0 - c * y_0 - α_0 * y_1` and
`μ_k(y) = -r_k + e_k * y_(k-1) - α_k * y_(k+1)` for `k ≥ 1` (`y_n = 0`), where
`r = a.rates`, `c = a.selfLimitation`, `α = a.attack`, `e = a.efficiency`. The predicate
asks that `X` is jointly measurable in `(t, x, ω)` and that, for every `x` with
nonnegative coordinates, each `X t x · k` is integrable and almost surely the path
`t ↦ X t x ω` is continuous, starts at `x`, keeps each coordinate with `x k = 0` at `0`,
and keeps each coordinate with `x k > 0` positive with
`log X_k(t) = log x_k + ∫₀ᵗ logDrift a Γ (X s) k ds + E_k(t)` (Itô's formula; `logDrift`
is `μ_k` minus `(Γᵀ * Γ) k k / 2`).
