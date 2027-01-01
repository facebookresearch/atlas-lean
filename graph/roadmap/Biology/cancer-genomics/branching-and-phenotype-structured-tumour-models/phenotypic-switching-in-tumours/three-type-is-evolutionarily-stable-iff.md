# Three types: the evolutionarily stable strategy with `U_A > U_B > U_E`

In a tumour of
`n ≥ 2` cells of types A, B, E in proportions `x_A`, `x_B = 1 - x_A - x_E`, `x_E`, with at least
one cell of each type (`1 ≤ n x_A`, `1 ≤ n x_B`, `1 ≤ n x_E`), resource value `v > 0` and fighting
cost `c > v`, a strategy `α = (α_A, α_B, α_E)` with values in `[0, 1]` is an evolutionarily stable
strategy with `U_A > U_B > U_E` at `(α, α)` if and only if `x_A < x̄_A`, `x_E < x̄_E` and
`α = (0, ((n - 1) v / c - n x_E) / (n - n x_A - n x_E - 1), 1)`. Here
`x̄_A = (1 - v / c) (1 - 1 / n)` and `x̄_E = (v / c) (1 - 1 / n)`.

## Sources

- Laruelle et al., Bull. Math. Biol. 85 (2023) 72, PMC10279587, Proposition 1 and Eq. (6), proved in Appendices B and C.
