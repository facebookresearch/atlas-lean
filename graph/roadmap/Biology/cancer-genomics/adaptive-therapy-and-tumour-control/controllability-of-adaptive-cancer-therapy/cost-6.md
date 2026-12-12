# Tracking cost (1.4)

For a state `s` and a control `χ`, `𝒥` is the sum of the terms
`α₁/2 ‖φ - φ_Q‖²_{L²(Q)}`, `α₂/2 ‖φ(T) - φ_Ω‖²_{L²(Ω)}`, `α₃ ∫_Ω φ(T)`,
`α₄/2 ‖σ - σ_Q‖²_{L²(Q)}`, `α₅/2 ‖σ(T) - σ_Ω‖²_{L²(Ω)}`, `α₆/2 ∫_Q γ(x, φ) ε(u) : ε(u)`,
`α₇/2 ‖z - z_Q‖²_{L²(Q)}`, `α₈ ∫_Ω z(T)` and `α₉/2 ∫_Q (χ₁² + χ₂²)`, where
`φ(T), σ(T), z(T)` are the slices of the state at `t = T`, `ε(u)` is
`ElasticPhaseFieldTumourControl.ControlProblem.strain` of the gradient field `Du`, `:` is
`ElasticPhaseFieldTumourControl.contract`, and `‖√γ(φ) ε(u)‖² = ∫_Q γ(x, φ) ε(u) : ε(u)`.

## Sources

- G. Cavalleri, A. Miranville, *DCDS-B* 32 (2026), arXiv:2503.17049v1, equation (1.4).
