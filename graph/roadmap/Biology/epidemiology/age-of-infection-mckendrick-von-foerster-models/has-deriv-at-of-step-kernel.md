# SIRD model with time-distributed recovery and death rates: fixed disease duration

**SIRD model with time-distributed recovery and death rates: fixed disease duration** (Ghosh,
Volpert and Banerjee 2022). Let `(S, I, R, D)` solve the model in a population of size `N` with
`I₀` initial cases (`IsSolution N I₀ β r d S I R D`), for recovery and death rates that are
constant up to a disease duration `τ > 0` and vanish from then on: `r(s) = r₀` and `d(s) = d₀` for
`0 ≤ s < τ`, and `r(s) = d(s) = 0` for `s ≥ τ`. Then, at every time `t ≥ τ`, with the incidence
`J = β S I / N`, `I'(t) = J(t) - (r₀ + d₀) ∫_{t-τ}^t J`, `R'(t) = r₀ ∫_{t-τ}^t J` and
`D'(t) = d₀ ∫_{t-τ}^t J`: recoveries and deaths come from the incidence of the last `τ` time units.

## Sources

- S. Ghosh, V. Volpert, M. Banerjee, *An epidemic model with time-distributed recovery and death rates*, Bull. Math. Biol. 84 (2022), 78, Section 2.3, (5)–(6).
