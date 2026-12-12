# Best-off payoff with two types

The function
`U_A**(x_A) = (v / 2) (1 - v / c) + (v² / (2 c)) (2 n (1 - x_A) - 1) / (n - n x_A - 1)`, the
first case of Eq. (2) of the source. It is defined for all real `x_A`; with Lean's `t / 0 = 0`
its last term is `0` when `n - n x_A - 1 = 0`.

## Sources

- Laruelle et al., Bull. Math. Biol. 85 (2023) 72, PMC10279587, Eq. (2), first case.
