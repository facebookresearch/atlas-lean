# Solution of the variational equation along a disease-free state

`(s, i)` solves the linear
part of system (20), with a disease-free state `S` in place of `𝒮`: `s' = (A - 2 S) s - β₀ S i` and
`i' = (β₀ S - (σ + g)) i` (the matrix `𝒥(t)` of the source) on every open interval
`(nT, (n + 1) T)`, `n ≥ 0`. It is right-continuous at every pulse time `nT`, `n ≥ 0`, and at every
pulse time `(n + 1) T` the component `s` has a left limit `s((n + 1) T⁻)` with
`s((n + 1) T) = (1 - p) s((n + 1) T⁻)`, while `i` is left-continuous there.

## Sources

- J. P. S. Maurício de Carvalho and A. A. Rodrigues, "Pulse vaccination in a SIR model: global dynamics, bifurcations and seasonality", arXiv:2312.02306v2 (2024), Section 7, proof of Proposition 3, system (20) and the matrix `𝒥(t)`.
