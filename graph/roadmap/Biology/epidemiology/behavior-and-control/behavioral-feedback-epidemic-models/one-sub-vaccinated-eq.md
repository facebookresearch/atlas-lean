# Vaccination under information: the unvaccinated proportion

Let `(S, I, R, D, ρ)` solve
the model (`IsSolution β r d P m S I R D ρ`) with a vaccination propensity `P` and an
information index `m` that are continuous. Then, for every `t ≥ 0`,
`1 - ρ(t) = (1 - ρ(0)) exp(-∫₀ᵗ P(m(I(ζ))) dζ)`.

## Sources

- S. Ghosh, M. Banerjee and V. Volpert, *An age-distributed immuno-epidemiological model with information-based vaccination decision*, arXiv:2404.00365v1 (2024), Section 4.1, the integral of (4.5) from `0` to `t`.
