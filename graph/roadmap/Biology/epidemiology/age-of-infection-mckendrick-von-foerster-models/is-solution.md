# SIRD model with time-distributed recovery and death rates

**SIRD model with time-distributed recovery and death rates** (Ghosh, Volpert and Banerjee
2022). In a closed population of size `N > 0`, `IsSolution N I₀ β r d S I R D` states that the
numbers `S`, `I`, `R`, `D` of susceptible, infected, recovered and dead individuals solve, at
every time `t > 0`, with the incidence `J(t) = β(t) S(t) I(t) / N`,

`S'(t) = -J(t)`,   `I'(t) = J(t) - ∫₀ᵗ (r(t - η) + d(t - η)) J(η) dη`,
`R'(t) = ∫₀ᵗ r(t - η) J(η) dη`,   `D'(t) = ∫₀ᵗ d(t - η) J(η) dη`,

and are continuous from the right at `0`, with `S(0) = N - I₀`, `I(0) = I₀ > 0` and
`R(0) = D(0) = 0`. Here `β` is the transmission rate, and `r(s), d(s) ≥ 0` are the recovery and
death rates at time `s ≥ 0` since infection, integrable on `[0, ∞)` with
`∫₀^∞ (r(s) + d(s)) ds ≤ 1`. The integrals start at `0` because there is no incidence before
time `0`.

## Sources

- S. Ghosh, V. Volpert, M. Banerjee, *An epidemic model with time-distributed recovery and death rates*, Bull. Math. Biol. 84 (2022), 78, Section 2.1, model (2a)–(2d), with `S(0) = N - I₀` in place of the source's `S(0) = N`.
