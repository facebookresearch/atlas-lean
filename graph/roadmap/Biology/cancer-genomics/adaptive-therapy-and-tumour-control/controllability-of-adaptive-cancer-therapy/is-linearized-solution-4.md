# Linearized state system

For a state `(μ, φ, σ)` and a direction `v` (`v 0 = h₁`,
`v 1 = h₂`), `(η, ξ, θ)` solves the linearized system when there are `ηt, ξt, θt` and
`lη, lξ, lθ` such that `(η, ηt, lη)` and `(θ, θt, lθ)` are parabolic trajectories and
`(ξ, ξt, lξ)` is a phase-field trajectory (`IsPhaseTrajectory`),
`η 0 = ξ 0 = θ 0 = 0` almost everywhere on `Ω`, and, almost everywhere on `Q`, with
`G = σ + χ (1 - φ) - μ`,

* `α ηt + ξt - lη = P(φ) (θ - χ ξ - η) + P'(φ) G ξ - h h₁`,
* `β ξt - lξ - η = χ θ - F''(φ) ξ`,
* `θt - lθ + χ lξ = -P(φ) (θ - χ ξ - η) - P'(φ) G ξ + h₂`,

where `P' = deriv P` and `F'' = deriv (deriv (F₁ + F₂))`.

## Sources

- J. Sprekels and F. Tröltzsch, ESAIM Control Optim. Calc. Var. 30 (2024) 13, arXiv:2306.06389v1, Section 2, system (2.16)–(2.20) with `λ₁ = λ₂ = 1`, `λ₃ = λ₄ = 0`, and Lemma 2.4 (solutions in `Z × X̃ × Z`).
