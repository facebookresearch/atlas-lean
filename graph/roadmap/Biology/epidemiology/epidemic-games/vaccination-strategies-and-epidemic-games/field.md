# ODE of the vaccination game with dynamic vaccine availability

For a response
`q : ℝ → ℝ → ℝ` (in the model, the vaccination probability at the infected and vaccinated
fractions `θ` and `ψ`; the definition takes any real function) and a state `x = (θ, ψ, η)`
(`x 0, x 1, x 2`), where `η` is the size variable, `field P q x` is

`(θ λ / (η ϱ) (1 - θ - ψ - 1 / ρ), 1 / (η ϱ) ((1 - θ - ψ) q(θ, ψ) (ν_b + ν_e ψ) - b ψ),`
  `(b - d) / ϱ - η)`,

with `ϱ = b + d + λ θ φ + (ν_b + ν_e ψ) φ + r θ`, `φ = 1 - θ - ψ` and `ρ = λ / (r + b)`;
division by zero gives `0`.

## Sources

- V. Singh and V. Kavitha, "Stochastic vaccination game among influencers, leader and public", arXiv:2304.02380v2 (2023), Section 3, ODE (2), there with the response `ϖ(ψ) = min {1, β ψ}`. Standard; not stated in the cited source: the convention for division by zero.
