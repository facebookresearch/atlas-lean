# The `⌈λ₀⌉`-fraction hypofractionated schedule is feasible and exhausts the budget

Let
`λ₀ = max 1 (γ_OAR / φ₀ d_max)` and `ρ₀ = γ_OAR / φ₀ d_min`, where `φ₀ r = α₀ δ r + β₀ δ² r²`. If
`⌊λ₀⌋ < ⌊ρ₀⌋`, then with `N = ⌈λ₀⌉` the schedule `hypoSchedule N`, with
`K = ⌊(N φ₀ d_max - γ_OAR) / (φ₀ d_max - φ₀ d_min)⌋` (`minDoseCount N`) doses `d_min`, one dose `d*`
with `φ₀ d* = γ_OAR - K φ₀ d_min - (N - K - 1) φ₀ d_max` (`intermediateDose N`) and `N - K - 1`
doses `d_max`, all `d_min` when `K ≥ N`, is feasible and has `E_OAR = γ_OAR`, and its intermediate
dose satisfies `φ₀ d* = γ_OAR - K φ₀ d_min - (N - K - 1) φ₀ d_max` and `d_min < d* ≤ d_max`.

## Sources

- Fernández and Fernández, arXiv:2102.08237, (22)–(26) and Theorem 8.
