# The hypofractionated schedule beats every treatment with at least as many fractions

Let
`ω_δ = α_T / β_T - α₀ / (β₀ δ)` and `φ₀ r = α₀ δ r + β₀ δ² r²`. If `ω_δ < 0` and `N` satisfies
`N φ₀ d_min ≤ γ_OAR ≤ N φ₀ d_max`, every feasible treatment of `M ≥ N` fractions has tumor effect
`E_T = α_T ∑ dᵢ + β_T ∑ dᵢ²` at most that of `hypoSchedule N`:
`K = ⌊(N φ₀ d_max - γ_OAR) / (φ₀ d_max - φ₀ d_min)⌋` (`minDoseCount N`) doses `d_min`, one dose `d*`
with `φ₀ d* = γ_OAR - K φ₀ d_min - (N - K - 1) φ₀ d_max` (`intermediateDose N`) and `N - K - 1`
doses `d_max`, all `d_min` when `K ≥ N`. With `M = N` this bounds every feasible treatment of `N`
fractions; the feasibility of `hypoSchedule N` is not part of this statement
(`feasible_hypoSchedule` proves it for `N = ⌈λ₀⌉`). For `M > N` it is the monotonicity in `N`
behind the hypofractionation theorem.

## Sources

- Fernández and Fernández, arXiv:2102.08237, Theorem 5 with Proposition 1 ii), and Appendix 1, (43).
