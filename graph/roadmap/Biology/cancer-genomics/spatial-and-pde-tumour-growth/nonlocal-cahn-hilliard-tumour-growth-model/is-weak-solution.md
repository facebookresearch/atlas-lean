# Weak solution on `(0, T)`

With `μ t = chemicalPotential (φ t) (σ t)`,
`S = P(φ) (σ + χ (1 - φ) - μ)` (`source`) and `Q = (0, T) × Ω`:

* `φ`, `σ` and `μ` lie in `L²(0, T; H¹(Ω))` with gradients `Dφ`, `Dσ`, `Dμ` (`IsL2H1`);
* `φ` and `σ` are weakly continuous with values in `L²(Ω)` on `[0, T]`
  (`IsWeaklyContinuousL2On`), with `φ 0 = φ₀` and `σ 0 = σ₀` almost everywhere on `Ω`;
* the fluxes `m(φ) Dμ i` and `n(φ) (Dσ i - χ Dφ i)` and the source `S` are integrable on `Q`;
* for every `t ∈ [0, T]` and every `C^∞` function `ζ : ℝ³ → ℝ`,
  `∫_Ω φ(t) ζ = ∫_Ω φ₀ ζ - ∫_{(0,t) × Ω} (m(φ) ∑ᵢ Dμ i ∂ᵢζ - S ζ)` and
  `∫_Ω σ(t) ζ = ∫_Ω σ₀ ζ - ∫_{(0,t) × Ω} (n(φ) ∑ᵢ (Dσ i - χ Dφ i) ∂ᵢζ + S ζ)`.

## Sources

- S. Frigeri, K. F. Lam and E. Rocca, arXiv:1703.03553v1, Definition 2.1 with the weak formulation (2.2a)–(2.2b).
