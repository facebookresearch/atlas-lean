# Best-off payoff with three types

The function
`U_A***(x_A, x_E) = (v / 2) (1 - v / c) + (v² / (2 c)) (2 n (1 - x_A - x_E) - 1) / D -
(v / 2) n x_E / (D (n - 1))` with `D = n - n x_A - n x_E - 1`, Eq. (7) of the source. It is
defined for all real `x_A`, `x_E`; with Lean's `t / 0 = 0` both fractions are `0` when `D = 0`,
and the last one is `0` when `n = 1`.

## Sources

- Laruelle et al., Bull. Math. Biol. 85 (2023) 72, PMC10279587, Eq. (7).
