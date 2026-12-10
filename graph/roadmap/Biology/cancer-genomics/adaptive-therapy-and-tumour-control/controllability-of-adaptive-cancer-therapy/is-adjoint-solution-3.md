# Weak solution of the adjoint system

For a state `(μ, φ, σ)`, `(p, q, r)` is a weak
adjoint solution when there are `pt, lp, rt, lr` and `Dq` such that `(p, pt, lp)` and
`(r, rt, lr)` are parabolic trajectories, `p, r ∈ L^∞(Q)`, `q ∈ L²(Q)` with weak spatial
gradient `Dq ∈ L²(Q)³` (`IsWeakPartialDerivOn` for almost every time) and
`‖q(t)‖_{L²(Ω)} ≤ C` for almost every `t`, `p T = r T = 0` almost everywhere on `Ω`, almost
everywhere on `Q`

* `-α pt - lp - q + P(φ) (p - r) = 0`,
* `-rt - lr - χ q - P(φ) (p - r) = 0`,

and, for every `C^∞` compactly supported `ψ : ℝ × ℝ³ → ℝ` with support in `(0, ∞) × ℝ³`,
`∬_Q [(p + β q) ∂ₜψ + Dq · ∇ₓψ + (χ lr + F''(φ) q - P'(φ) G (p - r) + χ P(φ) (p - r) -`
`b₁ (φ - φ̂_Q)) ψ] = ∫_Ω b₂ (φ(T) - φ̂_Ω) ψ(T, ·)`, where `G = σ + χ (1 - φ) - μ`,
`P' = deriv P` and `F'' = deriv (deriv (F₁ + F₂))`. The test functions need not vanish on `∂Ω` or
at `t = T`, and the right-hand side carries the source's terminal datum `b₂ (φ(T) - φ̂_Ω)`.

## Sources

- J. Sprekels and F. Tröltzsch, ESAIM Control Optim. Calc. Var. 30 (2024) 13, arXiv:2306.06389v1, Section 3, adjoint system (3.1)–(3.5), regularity (3.6)–(3.9) and weak form (3.10)–(3.13).
