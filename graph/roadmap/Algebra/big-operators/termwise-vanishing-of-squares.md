# Termwise vanishing of a finite sum of squares

Let $R$ be a nontrivial semiring with identity and a linear order. Assume $0\le1$, addition strictly preserves the order, multiplication on either side by a positive element strictly preserves the order, and whenever $a\le b$ in $R$ there is a $c\in R$ with $b=a+c$. For a set $I$, a finite subset $S\subseteq I$ and a function $f:I\to R$,

$$
\sum_{i\in S} f(i)^2=0\quad\Longleftrightarrow\quad f(i)=0\text{ for every }i\in S.
$$

The sum over the empty set is zero. Multiplication in $R$ need not commute.

## Sources

- Mathlib: [Finset.sum_sq_eq_zero_iff](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Order/BigOperators/Ring/Finset.lean#L92 "Finset.sum_sq_eq_zero_iff").
