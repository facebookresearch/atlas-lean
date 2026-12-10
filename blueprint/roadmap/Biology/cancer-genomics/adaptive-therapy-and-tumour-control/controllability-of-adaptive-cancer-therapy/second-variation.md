# Second variation of the smooth cost

For a state `(μ, φ, σ)`, adjoint components
`p, q, r`, a direction `v` and a linearized solution `(η, ξ, θ)`, with `G = σ + χ (1 - φ) - μ`,
`secondVariation = b₁ ∬_Q ξ² + b₂ ∫_Ω ξ(T)² + b₃ ∬_Q ∑ᵢ (v i)² +`
`∬_Q [2 P'(φ) ξ (θ - χ ξ - η) (p - r) + P''(φ) G (p - r) ξ² - F'''(φ) ξ² q]`, where
`P' = deriv P`, `P'' = deriv (deriv P)` and `F''' = deriv (deriv (deriv (F₁ + F₂)))`.

## Sources

- J. Sprekels and F. Tröltzsch, ESAIM Control Optim. Calc. Var. 30 (2024) 13, arXiv:2306.06389v1, Section 3.3, (3.40) with `h = k = v`, and (3.50).
