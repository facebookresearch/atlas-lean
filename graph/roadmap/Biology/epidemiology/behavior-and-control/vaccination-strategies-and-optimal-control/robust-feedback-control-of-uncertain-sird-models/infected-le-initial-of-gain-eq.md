# Boundary gain keeps the infected count at most its start

For bounds `B` with
`B.δmax < B.vmin * (1 - B.dmax) / B.vmax`, rate sequences `δ v d` with `InRanges B δ v d`,
initial counts `S₀` and `I₀ ≥ 0` and every day `k`, the infected count of
`trajectory δ v d (B.δmax / B.vmin) S₀ I₀` satisfies `I(k) ≤ I₀`.

## Sources

- C.-H. Hsieh, "On control of epidemics with application to COVID-19", arXiv:2011.00790 (2020), Theorem 4.2 (ii). https://doi.org/10.48550/arXiv.2011.00790
