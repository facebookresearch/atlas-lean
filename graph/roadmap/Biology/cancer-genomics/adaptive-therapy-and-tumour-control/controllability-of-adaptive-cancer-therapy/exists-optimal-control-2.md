# Existence of an optimal therapy

**Existence of an optimal therapy** (Fornoni, Theorem 5.2). Assume `N ∈ {2, 3}`,
`Ω = {ρΩ < 0}` is a bounded connected `C²` domain, `T > 0`, hypotheses A1–A7, B1, B2, no
chemotaxis (`χ = 0`), C1 (nonnegative weights, not all zero), C2 (`L²` targets), C3 (`L^∞` box
bounds with `u_min ≤ u_max`, `v_min ≤ v_max`), C4 (`P, h ∈ C² ∩ L^∞`) and C5 (compatible `H²`
initial data `φ₀, σ₀` with fields `Gφ₀, Hφ₀, Gσ₀, Hσ₀`), and assume moreover
`(φ₀, σ₀) ∈ M^{5/3,6}` with gradients `Gφ₀, Gσ₀` (`Model.IsCompatibleWsp` with `s = 2 - 2/6`, the
initial trace space of the strong class). Then problem (CP) has an optimal control:
`(ū, v̄) ∈ 𝒰_ad × 𝒱_ad` with a strong solution `(φ̄, μ̄, σ̄)` such that
`𝒥(φ̄, σ̄, ū, v̄) ≤ 𝒥(φ, σ, u, v)` for every admissible `(u, v)` and strong solution `(φ, μ, σ)`
for it (`ControlProblem.IsOptimalControl`).

## Sources

- M. Fornoni, *Maximal regularity and optimal control for a non-local Cahn–Hilliard tumour growth model*, J. Differential Equations 410 (2024), 382–448, arXiv:2402.04204, Theorem 5.2.
