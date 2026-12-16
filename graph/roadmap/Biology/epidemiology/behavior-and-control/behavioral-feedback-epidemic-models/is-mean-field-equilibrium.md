# Mean-field equilibrium of the presymptomatic-spread epidemic game

For a set `Θ` of agent
attributes with weights `p θ`, agent parameters `m θ`, feedback laws `ψ θ`, state weights
`ρ θ` and mean-field processes `β`, `α`: an equilibrium of the infectious activity for the reward
`α` (`IsEquilibriumForReward`) in which, for `t ≥ 0`,
`α_t = ∑_θ p(θ) (ρ_t(r; θ) + ∑_{x ∈ {s, a, i}} ψ_t(x; θ) ρ_t(x; θ))`, the sum of a summable
family (`HasSum`).

## Sources

- Olmez et al., arXiv:2111.10422v1, Section II.C (Definition 1: a fixed point `Ξ(Ψ(β, α)) = (β, α)`, with `Ξ` given by (1)–(2), the population flows of `IsStateActivityLaw` for `η = λ^{AR} = 0`, and restricted to feedback laws in Remark 2) and Section III.B (the mean-field terms of feedback laws).
