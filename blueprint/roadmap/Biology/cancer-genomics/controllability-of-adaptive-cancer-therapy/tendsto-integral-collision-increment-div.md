# Quasi-invariant limit of the kinetic equation

Let `φ` be differentiable with
differentiable `φ'`, `|φ'| ≤ M₁`, `|φ''| ≤ M₂` and `K`-Lipschitz `φ''`. Let `ν_ε` be a
probability law of the noise `η` for every real `ε`, and for every transition size `ε > 0` let
`ν_ε` have `∫ |η|³ dν_ε < ∞`, mean `0` and variance `ε σ²`; assume `(∫ |η|³ dν_ε) / ε → 0` as
`ε → 0⁺`. For every `ε > 0` let `Φε(ε, ·)` be measurable with `|Φε(ε, x / x_L)| ≤ ε g(x)` for
`x > 0`, and let `Φε(ε, x / x_L) / ε → Φ_δ(x / x_L)` as `ε → 0⁺` for every `x > 0`.
Let `f` be measurable, `f ≥ 0` on
`(0, ∞)`, with `(x g(x) + x² g(x)² + x³ g(x)³ + x² + x³) f(x)` integrable on `(0, ∞)`. Then, in the
time scale `τ = ε t`, the right-hand side of the weak kinetic equation converges to that of the weak
Fokker–Planck equation: `(1 / ε) ∫_{(0, ∞)} ⟨φ(x') - φ(x)⟩ f(x) dx → ∫_{(0, ∞)} (L φ)(x) f(x) dx` as
`ε → 0⁺`, where `x' = x + Φε(ε, x / x_L) x + x η` and
`(L φ)(x) = Φ_δ(x / x_L) x φ'(x) + (σ² / 2) x² φ''(x)`.

## Sources

- A. Medaglia et al., arXiv:2110.05814, Section 2.2, equations (8) to (11).
