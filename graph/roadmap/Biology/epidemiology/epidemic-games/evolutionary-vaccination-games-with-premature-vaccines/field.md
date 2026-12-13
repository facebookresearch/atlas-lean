# ODE of the vaccination game with a premature vaccine

For a response
`q : ℝ → ℝ → ℝ` (in the model, the vaccination probability at the infected and vaccinated
fractions `θ` and `ψ`; the definition takes any real function) and a state `x = (θ, ψ, η)`
(`x 0, x 1, x 2`), where `η` is the size variable, `field P q x` is

`(θ / (η ϱ) (φ λ - r - d_e - (b - d_e θ)), 1 / (η ϱ) (q(θ, ψ) φ ν - (b - d_e θ) ψ),`
  `(b - d - d_e θ) / ϱ - η)`,

with `φ = 1 - θ - ψ` and `ϱ = b + d + d_e θ + λ θ φ + ν φ + r θ`; division by zero gives `0`.

## Sources

- V. Singh, K. Agarwal, Shubham and V. Kavitha, "Evolutionary vaccination games with premature vaccines to combat ongoing deadly pandemic", arXiv:2109.06008v1 (2021), Section 3, ODE (11), without its indicator `1{η > δ}`. Standard; not stated in the cited source: the convention for division by zero.
