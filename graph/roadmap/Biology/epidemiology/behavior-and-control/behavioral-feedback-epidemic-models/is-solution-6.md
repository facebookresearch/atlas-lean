# Immuno-epidemic model with information-driven vaccination and distributed recovery

`IsSolution β r d P m S I R D ρ` states that, at every time `t > 0`, with the incidence
`J(t) = β S(t) (1 - ρ(t)) I(t)` (`incidence`),

`S'(t) = -J(t)`,   `I'(t) = J(t) - ∫₀ᵗ r(t - ζ) J(ζ) dζ - ∫₀ᵗ d(t - ζ) J(ζ) dζ`,
`R'(t) = ∫₀ᵗ r(t - ζ) J(ζ) dζ`,   `D'(t) = ∫₀ᵗ d(t - ζ) J(ζ) dζ`,
`ρ'(t) = P(m(I(t))) (1 - ρ(t))`,

that `S`, `I`, `R`, `D` and `ρ` are continuous from the right at `0`, and that the recovery and
death kernels satisfy `r(s), d(s) ≥ 0` for `s ≥ 0`, are integrable on `[0, ∞)` and satisfy
`∫_ζ^{t₀} (r(ξ - ζ) + d(ξ - ζ)) dξ ≤ 1` for all `ζ < t₀`. Here `S`, `I`, `R`, `D` are the numbers
of susceptible, infected, recovered and dead individuals, `ρ` is the vaccinated proportion,
`m(I)` is the information index and `P(m)` the vaccination propensity.

## Sources

- S. Ghosh, M. Banerjee and V. Volpert, *An age-distributed immuno-epidemiological model with information-based vaccination decision*, arXiv:2404.00365v1 (2024), Section 4, system (4.1)–(4.5), and Section 2.2, condition (2.10) on the kernels.
