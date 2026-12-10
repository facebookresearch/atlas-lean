# Susceptible transfer matrix

The `(n + 1) × (n + 1)` matrix whose entry `(i, j)` is the sum
of `-outRate n P j` if `i = j`, of `boost P j` if `i = 0` and `j ≠ 0`, and of `wane P j` if
`i = j + 1` (each term is `0` when its condition fails, and `i`, `j` are compared as natural
numbers). Its diagonal holds minus the outflow rates, its first row the booster rates of the stages
`j ≥ 1`, and its subdiagonal the waning rates.

## Sources

- S. Elgart, *A perturbative approach to the analysis of many-compartment models characterized by the presence of waning immunity*, arXiv:2109.05605v2 (2021), Section 3.2, the matrix `A` of Eq. (3.2) (the matrix `M` of Eq. (3.14)).
