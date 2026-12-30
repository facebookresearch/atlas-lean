# A finite product vanishes exactly when a factor vanishes

Let $M$ be a commutative monoid with an absorbing zero distinct from $1$. Suppose $M$ has no zero divisors: $ab=0$ forces $a=0$ or $b=0$. For a finite subset $S$ of a set $I$ and a function $f:I\to M$, the product $\prod_{i\in S}f(i)$ equals zero if and only if $f(i)=0$ for some $i\in S$. The empty product is $1$.

## Idea

If the product is zero, separating one factor leaves a two-factor equation. Either the separated factor is zero or the shorter product is zero. Repeating the test cannot end at an empty zero product, since $1\ne0$.

Source: Mathlib, [`Finset.prod_eq_zero_iff`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/BigOperators/GroupWithZero/Finset.lean#L57 "Finset.prod_eq_zero_iff").

## Statements

- [A finite product vanishes exactly when a factor vanishes](statement.md)
