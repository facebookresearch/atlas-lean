# The $p$th power of a sum of commuting elements in characteristic $p$

Let $p$ be prime and let $R$ be a semiring with identity of characteristic $p$. This means that $n\cdot 1_R=0$ for a natural number $n$ exactly when $p$ divides $n$. If $x,y\in R$ satisfy $xy=yx$, then

$$
(x+y)^p=x^p+y^p.
$$

Only these two elements need to commute. Multiplication in $R$ need not be commutative.

## Sources

- Mathlib, [`add_pow_char_of_commute`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/CharP/Lemmas.lean#L145-L148), with the [semiring assumption](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/CharP/Lemmas.lean#L119-L120) and the [definition of characteristic](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/CharP/Defs.lean#L46-L48).
