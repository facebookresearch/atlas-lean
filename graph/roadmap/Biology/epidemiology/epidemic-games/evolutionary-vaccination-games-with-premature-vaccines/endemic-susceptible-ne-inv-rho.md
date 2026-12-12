# With excess deaths the endemic susceptible fraction is not `1 / ρ`

For rates with
`λ > 0` and `d_e > 0`, and reals `θ ≠ 0` and `ψ`: the `θ`-equation
`θ (φ λ - r - d_e - (b - d_e θ)) = 0`, with `φ = 1 - θ - ψ`, holds iff
`φ = (r + b + d_e - d_e θ) / λ`, and this value differs from `1 / ρ = (r + b + d_e) / λ`, with
`ρ = λ / (r + b + d_e)`; for `d_e = 0`, `1 / ρ` is the susceptible fraction at the endemic
equilibria (`endemic_susceptible_eq`).

Derived here, not the source's: V. Singh, K. Agarwal, Shubham and V. Kavitha, "Evolutionary
vaccination games with premature vaccines to combat ongoing deadly pandemic", arXiv:2109.06008v1
(2021), Section 5, give the zero (`endemic_susceptible_eq`), but neither its converse nor its
comparison with `1 / ρ`.
