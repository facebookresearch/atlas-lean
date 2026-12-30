# When a sum of squares vanishes in an ordered semiring

Let $R$ be a semiring with identity, not necessarily commutative, with a total order. Assume that $0<1$, addition of a fixed element preserves and reflects the order, and multiplication on either side by a positive element preserves strict inequalities. Also assume that for each $x\le y$ in $R$ there exists $z\in R$ with $y=x+z$.

For any set $X$, finite subset $I\subseteq X$ and function $a:X\to R$,

$$
\sum_{i\in I} a(i)^2=0 \quad\Longleftrightarrow\quad a(i)=0\text{ for every }i\in I.
$$

Only the values on $I$ matter. For $I=\varnothing$ the sum is zero and the condition on the right is vacuous.

## Sources

- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [Finset.sum_sq_eq_zero_iff](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Order/BigOperators/Ring/Finset.lean#L83-L93), with [IsStrictOrderedRing](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Order/Ring/Defs.lean#L72-L76) and [ExistsAddOfLE](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Order/Monoid/Unbundled/ExistsOfLE.lean#L27-L29).
