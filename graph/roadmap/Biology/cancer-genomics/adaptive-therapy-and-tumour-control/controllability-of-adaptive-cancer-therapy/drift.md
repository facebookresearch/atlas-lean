# Drift of the colon cancer–immune system

For coefficients `P`, a state
`x = (T, N, L, C)` and doses `v = (u₁, u₂)`, the drift `F(x, v) ∈ ℝ⁴` has the components
`F₁, …, F₄` (Lean indices `0, …, 3`)

* `F₁ = a T (1 - b T) - c N T - D T - α₁ u₁ T`,
* `F₂ = e C - f N - p N T - α₂ u₁ N + β₂ u₂ N`,
* `F₃ = m L + j (T / (k + T)) L - q L T + (r₁ N + r₂ C) T - α₃ u₁ L + β₃ u₂ L`,
* `F₄ = α - β C - α₄ u₁ C`,

with `D = killRate P x` and `T / (k + T) = 0` when `k + T = 0`.

## Sources

- S. Roy and S. Pal, "Optimal personalized therapies in colon-cancer induced immune response using a Fokker-Planck framework", arXiv:2209.03812, Section 3.2, the drift of (3.5) and (3.6).
