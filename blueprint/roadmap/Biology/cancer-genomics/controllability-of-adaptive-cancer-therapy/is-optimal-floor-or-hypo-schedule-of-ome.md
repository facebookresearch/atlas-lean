# Hypofractionation when the tumor `α/β` ratio is small

Let `λ₀ = max 1 (γ_OAR / φ₀ d_max)`,
`ρ₀ = γ_OAR / φ₀ d_min` and `ω_δ = α_T / β_T - α₀ / (β₀ δ)`, where `φ₀ r = α₀ δ r + β₀ δ² r²`. If
`⌊λ₀⌋ < ⌊ρ₀⌋` and `ω_δ < 0`, then either `⌊λ₀⌋` fractions at `d_max` or the `⌈λ₀⌉`-fraction
schedule `hypoSchedule ⌈λ₀⌉` solves the healing problem `(P₁)` (maximize
`E_T(N, d) = α_T ∑ dᵢ + β_T ∑ dᵢ²` over `N ≥ 1` and doses `d` with
`E_OAR(N, d) = α₀ δ ∑ dᵢ + β₀ δ² ∑ dᵢ² ≤ γ_OAR` and `d_min ≤ dᵢ ≤ d_max`). With `N = ⌈λ₀⌉`, that
schedule has `K = ⌊(N φ₀ d_max - γ_OAR) / (φ₀ d_max - φ₀ d_min)⌋` (`minDoseCount N`) doses
`d_min`, one dose `d*` with `φ₀ d* = γ_OAR - K φ₀ d_min - (N - K - 1) φ₀ d_max`
(`intermediateDose N`) and `N - K - 1` doses `d_max`, all `d_min` when `K ≥ N`. The source's
hypothesis `ρ₀ ≥ 2` follows from `⌊λ₀⌋ < ⌊ρ₀⌋`.

## Sources

- Fernández and Fernández, arXiv:2102.08237, Theorem 8.
