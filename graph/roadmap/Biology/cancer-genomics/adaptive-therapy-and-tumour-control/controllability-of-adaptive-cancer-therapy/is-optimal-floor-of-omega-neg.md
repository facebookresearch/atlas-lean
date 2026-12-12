# Hypofractionation with `⌊λ₀⌋` fractions at maximal dose

Let
`λ₀ = max 1 (γ_OAR / φ₀ d_max)`, `ρ₀ = γ_OAR / φ₀ d_min` and `ω_δ = α_T / β_T - α₀ / (β₀ δ)`, where
`φ₀ r = α₀ δ r + β₀ δ² r²`. If `⌊λ₀⌋ < ⌊ρ₀⌋`, `ω_δ < 0`, the treatment of `⌊λ₀⌋` fractions at
`d_max` is feasible and its tumor effect is at least that of `hypoSchedule ⌈λ₀⌉` (`K` doses `d_min`,
at most one intermediate dose, the rest `d_max`), then it solves the healing problem `(P₁)`
(maximize `E_T(N, d) = α_T ∑ dᵢ + β_T ∑ dᵢ²` over `N ≥ 1` and doses `d` with
`E_OAR(N, d) = α₀ δ ∑ dᵢ + β₀ δ² ∑ dᵢ² ≤ γ_OAR` and `d_min ≤ dᵢ ≤ d_max`).

## Sources

- Fernández and Fernández, arXiv:2102.08237, Theorem 8 i) and Table 1.
