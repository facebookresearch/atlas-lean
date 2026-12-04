# Weak solution

`(φ, μ, σ)` is a weak solution with initial data `(φ₀, σ₀)` when there are
gradients `Dφ, Dμ, Dσ` with:

* `φ, σ ∈ C⁰([0, T]; L²(Ω))` (`IsL2Continuous`), `φ 0 = φ₀` and `σ 0 = σ₀` a.e. in `Ω`;
* `φ, μ, σ ∈ L²(0, T; H¹(Ω))` with these gradients, `φ ∈ L²(0, T; H³(Ω))`, and
  `φ ∈ L^∞(0, T; H¹(Ω))`: an `M` bounds `‖φ t‖_{L²}` and every `‖Dφ i t‖_{L²}` for a.e. `t`;
* for every `θ ∈ C_c^∞(0, T)` and every `ζ ∈ H¹(Ω)` with weak gradient `Dζ`,
  `-∫₀ᵀ θ' (φ, ζ) + ∫₀ᵀ θ (∇μ, ∇ζ) = ∫₀ᵀ θ (S(φ, σ, μ) - c h(φ), ζ)`,
  `∫₀ᵀ θ (μ, ζ) = ∫₀ᵀ θ ((∇φ, ∇ζ) + (F'(φ), ζ) - χ (σ, ζ))`, and
  `-∫₀ᵀ θ' (σ, ζ) + ∫₀ᵀ θ (∇σ - χ ∇φ, ∇ζ) = ∫₀ᵀ θ (-S(φ, σ, μ) + 1 - σ, ζ)`,
  where `(·, ·)` is the `L²(Ω)` product and `S` is `proliferation`.

## Sources

- Agosti, Beretta, Cavaterra, Fornoni and Rocca, arXiv:2409.15925, Theorem 3.2, (3.2)–(3.4).
