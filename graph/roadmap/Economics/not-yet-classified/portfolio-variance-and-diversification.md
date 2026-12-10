# Portfolio variance and diversification across uncorrelated assets

Under a probability
measure `μ`, for every `n ≥ 1` and every `L²(μ)` family `R : Fin n → Ω → ℝ`, the variance of
`∑ i, w i * R i` is `wᵀ Σ w`, where `Σ i j = cov[R i, R j; μ]` and the real weights `w` are
arbitrary. If a sequence `R : ℕ → Ω → ℝ` is square-integrable in each coordinate, has zero
covariance between every two distinct indices, and satisfies `Var[R i; μ] ≤ σ²` for all `i`
for some fixed real `σ`, then the variance `V n` of the equal-weight sum of its first `n` returns
is `(∑ i < n, Var[R i; μ]) / n² ≤ σ²/n` for `n ≥ 1`, and `V n → 0` as `n → ∞`.
The sequence starts at index zero; its `n = 0` term uses the empty sum (zero) and Lean's
`1 / 0 = 0` convention. Neither independence nor equality of the individual variances is required.

See Sanjiv Ranjan Das, *Portfolio Optimization*, § “Diversification of a portfolio”, first three
displayed equations. The uniform bound and limit are derived for the uncorrelated case.
