# Solution of the pulse-vaccinated SI model

`(S, I)` solves `S' = S (A - S) - β₀ I S`,
`I' = β₀ I S - (σ + g) I` on every open interval `(nT, (n + 1) T)`, `n ≥ 0`, is right-continuous at
every pulse time `nT`, `n ≥ 0`, and at every pulse time `(n + 1) T` the susceptibles have a left
limit `S((n + 1) T⁻)` with `S((n + 1) T) = (1 - p) S((n + 1) T⁻)`, while the infected are
left-continuous there. For `T > 0`, values at negative times are unconstrained.

## Sources

- J. P. S. Maurício de Carvalho and A. A. Rodrigues, "Pulse vaccination in a SIR model: global dynamics, bifurcations and seasonality", arXiv:2312.02306v2 (2024), Section 3.4, system (8).
