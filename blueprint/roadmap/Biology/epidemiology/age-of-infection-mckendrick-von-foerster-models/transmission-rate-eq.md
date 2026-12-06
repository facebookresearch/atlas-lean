# Transmission rate in the SIRD model with time-distributed recovery and death rates

**Transmission rate in the SIRD model with time-distributed recovery and death rates** (Ghosh,
Volpert and Banerjee 2022). Let `(S, I, R, D)` solve the model in a population of size `N` with
`I₀` initial cases (`IsSolution N I₀ β r d S I R D`), for a transmission rate `β` continuous on
`[0, ∞)`, and let `t ≥ 0` with `I(t) ≠ 0` and `S(t) ≠ 0`. Then, with the incidence
`J = β S I / N`, `β(t) = N J(t) / (I(t) (S(0) - ∫₀ᵗ J))`: the transmission rate is determined by
the incidence, the prevalence, the cumulative incidence and `S(0)`, whatever the kernels `r` and
`d`.

## Sources

- S. Ghosh, V. Volpert, M. Banerjee, *An epidemic model with time-distributed recovery and death rates*, Bull. Math. Biol. 84 (2022), 78, Section 6, Theorem 1, (12), which takes `S(0) = N` and so has `N - ∫₀ᵗ J` in the denominator.
