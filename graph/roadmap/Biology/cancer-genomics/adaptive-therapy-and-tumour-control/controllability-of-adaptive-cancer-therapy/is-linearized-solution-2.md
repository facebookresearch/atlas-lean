# Weak solution of the linearised system

For the reference state `(φ̄, μ̄, σ̄)` and the
increments `(δφ, δσ)`, `(ξ, η, ρ)` solves the linearised system when there are `Dξ`, `Lξ`, `Dρ`
with `ξ, ρ ∈ C⁰([0, T]; L²(Ω))`, `ξ 0 = δφ` and `ρ 0 = δσ` a.e. in `Ω`,
`ξ ∈ L²(0, T; W)` with gradient `Dξ` and Laplacian `Lξ` (`IsL2W`), `η ∈ L²(Q_T)`,
`ρ ∈ L²(0, T; H¹(Ω))` with gradient `Dρ`, `η = -Lξ + F''(φ̄) ξ - χ ρ` a.e. in `Q_T`, and for every
`θ ∈ C_c^∞(0, T)`:

* `-∫₀ᵀ θ' (ξ, w) - ∫₀ᵀ θ (η, Lw) = ∫₀ᵀ θ (G, w)` for every `w ∈ W` with gradient `Dw` and
  Laplacian `Lw`, where `G = A ξ + P(φ̄) (ρ - χ ξ - η) - h'(φ̄) c ξ` and `A` is `linCoeff`;
* `-∫₀ᵀ θ' (ρ, v) + ∫₀ᵀ θ (∇ρ - χ ∇ξ, ∇v) = -∫₀ᵀ θ (A ξ + P(φ̄) (ρ - χ ξ - η) + ρ, v)` for
  every `v ∈ H¹(Ω)` with gradient `Dv`.

The variational signs follow the strong form (5.4): the `ρ` term enters the second identity as
`-ρ`, in agreement with the linearisation of the nutrient equation.

## Sources

- Agosti, Beretta, Cavaterra, Fornoni and Rocca, arXiv:2409.15925, (5.2)–(5.6) and Theorem 5.4 (variational form (5.7)–(5.9)).
