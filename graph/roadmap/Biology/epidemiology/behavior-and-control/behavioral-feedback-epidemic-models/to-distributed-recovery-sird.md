# Information-driven vaccination as a time-varying transmission rate

Let `(S, I, R, D, ρ)`
solve the model (`IsSolution β r d P m S I R D ρ`) with `S(0) ≥ 0` and `I(0) > 0`. Then
`(S, I, R - R(0), D - D(0))` solves the SIRD model with time-distributed recovery and death
rates (`DistributedRecoverySIRD.IsSolution`) in a population of size `N = S(0) + I(0)` with
`I(0)` initial cases, the transmission rate `β N (1 - ρ(t))` and the same kernels: its
incidence `β N (1 - ρ(t)) S(t) I(t) / N` is `J(t)`.

## Sources

- S. Ghosh, M. Banerjee and V. Volpert, *An age-distributed immuno-epidemiological model with information-based vaccination decision*, arXiv:2404.00365v1 (2024), Section 2.1, (2.2)–(2.5) (the model with distributed recovery and death rates) and Section 4, (4.1)–(4.4).
