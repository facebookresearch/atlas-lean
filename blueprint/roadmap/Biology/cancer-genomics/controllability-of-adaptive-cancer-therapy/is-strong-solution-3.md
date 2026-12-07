# Strong solution of the state system

`(μ, φ, σ)` is a strong solution for the control `u`
when there are `μt, φt, σt` and `lμ, lφ, lσ` such that `(μ, μt, lμ)` and `(σ, σt, lσ)` are
parabolic trajectories (`IsParabolicTrajectory`), `(φ, φt, lφ)` is a phase-field trajectory
(`IsPhaseTrajectory`), `μ, σ ∈ L^∞(Q)`, `φ` takes values in `(-1, 1)` on `[0, T] × Ω̄`,
`μ 0 = μ₀`, `φ 0 = φ₀` and `σ 0 = σ₀` almost everywhere on `Ω`, and, almost everywhere on `Q`,

* `α μt + φt - lμ = P(φ) (σ + χ (1 - φ) - μ) - h u₁`,
* `β φt - lφ + F₁'(φ) + F₂'(φ) = μ + χ σ`,
* `σt - lσ = -χ lφ - P(φ) (σ + χ (1 - φ) - μ) + u₂`,

with `F₁' = deriv F₁`, `F₂' = deriv F₂`, `u₁ = u 0` and `u₂ = u 1`.

## Sources

- J. Sprekels and F. Tröltzsch, ESAIM Control Optim. Calc. Var. 30 (2024) 13, arXiv:2306.06389v1, Section 1, (1.2)–(1.6), and Section 2, Theorem 2.2, (2.4)–(2.6).
