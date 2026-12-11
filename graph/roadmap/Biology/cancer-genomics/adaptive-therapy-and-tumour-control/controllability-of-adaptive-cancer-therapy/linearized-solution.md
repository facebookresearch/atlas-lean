# Solution of the linearized system

For a strong solution `S` with control
`u = (P, χ, η, C)` and an increment `h = (h_P, h_χ, h_η, h_C)`, a triple `(ξ, ν, ζ)` such that
`ξ` is a forward primitive of `ξt` with initial value `0` with an `L²(Q)` gradient `Dξ` and
`ess sup_t (‖ξ(t)‖ + ∑ᵢ ‖∂ᵢξ(t)‖)` finite (norms of `L²(Ω)`), `ν, ζ` have `L²(Q)` gradients
`Dν, Dζ` and dual time-derivative bounds (`HasDualTimeDeriv`), and, for every `C^∞` function `ψ`
with compact support in `(-∞, T) × ℝᵈ`,

* `-∫_Q (ε ν + ξ) ∂ₜψ + ∫_Q ∇ν · ∇ψ =
  ∫_Q ((P σ - A) f'(φ) ξ + P ζ f(φ) + h_P σ f(φ)) ψ`,
* `-∫_Q ζ ∂ₜψ + ∫_Q ∇ζ · ∇ψ + ∫_Q (B ζ + C (ζ f(φ) + σ f'(φ) ξ) + h_C σ f(φ)) ψ =
  ∫_Q ∇(η ξ + h_η φ) · ∇ψ`,

and `ν = τ ∂ₜξ + a ξ - J * ξ + F''(φ) ξ - χ ζ - h_χ σ` a.e. in `Q`. Test functions need not vanish
at `t = 0` or on `(0, T) × ∂Ω`; in these forms the values `(ε ν + ξ)(0) = 0` and `ζ(0) = 0` and the
boundary conditions `∂ₙν = 0` and `∂ₙζ = ∂ₙ(η ξ + h_η φ)` enter weakly.

## Sources

- Rocca–Scarpa–Signori, arXiv:2009.11159, (3.53)–(3.57) and Theorem 3.2.
