# Forward exchange rate implied by no arbitrage

Take a two-currency market with spot rate `S`, forward rate `F`, gross domestic return `R_d`
and gross foreign return `R_f ≠ 0`, finitely many states `ω` (at least one) and any terminal
spot rate `S_T(ω)`, in which three assets trade: the domestic deposit (price `1`, payoff
`R_d`), one unit of foreign currency deposited abroad (price `S`, payoff `R_f S_T(ω)`) and a
long forward on one unit of foreign currency (price `0`, payoff `S_T(ω) - F`). If, for some
gross funding return `R > 0`, no portfolio of these assets has a funded gain (payoff minus `R`
times cost) that is nonnegative in every state and strictly positive in some state, then
`F = S R_d / R_f`.

## Remarks

In general, if $G_0$ is a group with zero and $a, b, c \in G_0$ with $b \ne 0$, then $c = a / b$ if and only if $c \cdot b = a$.

## Sources

- Mathlib, [`eq_div_iff`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/GroupWithZero/Units/Basic.lean#L352 "eq_div_iff"), for the remark.
