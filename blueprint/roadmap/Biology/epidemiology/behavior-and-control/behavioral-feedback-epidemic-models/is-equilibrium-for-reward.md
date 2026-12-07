# Equilibrium of the infectious activity for a given activity reward

For a set `Θ` of
agent attributes with weights `p θ`, agent parameters `m θ`, feedback laws `ψ θ`, state weights
`ρ θ`, an infectious-activity process `β` and an activity-reward process `α`: `β` is measurable
with `0 ≤ β_t ≤ 1` for `t ≥ 0`; `α` is measurable and bounded on `[0, ∞)`; for every `θ`, `ρ θ`
with the activity weights `ψ_t(x; θ) ρ_t(x; θ)` is a state–activity law under `β`; for `t ≥ 0`,
`β_t` is the `p`-weighted activity `β_t = ∑_θ p(θ) ∑_{x ∈ {a, i}} ψ_t(x; θ) ρ_t(x; θ)`, the sum
of a summable family (`HasSum`); and for every `θ`, `ψ θ` is optimal from the initial weights
`ρ θ 0` with some value (`IsOptimalFrom`) for `m θ`, `β` and `α`.

## Sources

- Olmez et al., arXiv:2111.10422v1, Section II.C (the space `M` of mean-field processes, for `β`, and the best-response condition `U = Ψ(β, α)` of Definition 1, restricted to feedback laws in Remark 2) and equation (1a) (the infectious activity `β`); Olmez et al., arXiv:2206.02222v1, Section V (Definition 1, `Ξ(Ψ(β)) = β`, with a given constant reward `α`).
