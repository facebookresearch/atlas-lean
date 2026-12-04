# Linearised system around a state

Around `(φ̄, μ̄, σ̄)` with control `ū` (the system for
`χ = 0`, as in Section 5), for perturbations `(du, dv)` (the source's `(h, k)`), the fields
`ξ, η, ϱ` with gradient fields `Dξ, Dη, Dϱ` satisfy: `ξ, ϱ` lie in the weak class and `η` in
`L^∞(0,T; L²(Ω)) ∩ L²(0,T; H¹(Ω))`; `η = A F''(φ̄) ξ + B a ξ - B J ∗ ξ` a.e. on `Q_T`;
for every time test function `θ` on `(0, T)` and test function `ζ`, with
`L = P'(φ̄)(σ̄ - μ̄) ξ + P(φ̄)(ϱ - η)`, the integrands are integrable on `Q_T` and
`∫ (-ξ ζ θ' + (⟪∇η, ∇ζ⟫ - (L - h'(φ̄) ū ξ - h(φ̄) du) ζ) θ) = 0`,
`∫ (-ϱ ζ θ' + (⟪∇ϱ, ∇ζ⟫ - (-L + dv) ζ) θ) = 0`; and `‖ξ(t)‖_{L²(Ω)}, ‖ϱ(t)‖_{L²(Ω)} → 0` as
`t → 0⁺`.

## Sources

- M. Fornoni, *Maximal regularity and optimal control for a non-local Cahn–Hilliard tumour growth model*, J. Differential Equations 410 (2024), 382–448, arXiv:2402.04204, system (5.2)–(5.6) and Theorem 5.3.
