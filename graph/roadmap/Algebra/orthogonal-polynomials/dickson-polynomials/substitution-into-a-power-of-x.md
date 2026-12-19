# Substitution into a power of $X$

Let $R$ be a semiring with identity, not necessarily commutative. For a polynomial $P\in R[X]$ and any natural number $k$,

$$
(X^k)\circ P=P^k.
$$

The left side substitutes $P$ for $X$ in $X^k$, with coefficients on the left. The right side is a product in $R[X]$. A zeroth power is one, including for $P=0$.

## Sources

- Mathlib, [`Polynomial.X_pow_comp`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Polynomial/Eval/Defs.lean#L433-L436 "Polynomial.X_pow_comp"). For the notation: [`Polynomial.comp`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Polynomial/Eval/Defs.lean#L378-L379 "Polynomial.comp"), [`Polynomial.comp_eq_sum_left`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Polynomial/Eval/Defs.lean#L381 "Polynomial.comp_eq_sum_left").
