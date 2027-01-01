# Indexed sums of squares

Let $R$ be a commutative semiring with identity, $I$ a finite subset of a set $X$, and $a:X\to R$. Then

$$
\sum_{i\in I} a(i)^2
$$

is a sum of squares in $R$, in the sense of starting at zero and successively adding a square on the left. This includes $I=\varnothing$, when the sum is zero.

## Sources

- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [IsSumSq.sum_sq](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Ring/SumsOfSquares.lean#L143-L145), with [IsSumSq](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Ring/SumsOfSquares.lean#L42-L44) for the inductive predicate.
