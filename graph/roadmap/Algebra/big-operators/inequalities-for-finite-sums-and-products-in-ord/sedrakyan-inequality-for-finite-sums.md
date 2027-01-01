# Sedrakyan's inequality for finite sums

Let $R$ be a linearly ordered commutative semifield: a commutative semiring with $0<1$ in which every nonzero element has a multiplicative inverse. Addition of a fixed element and multiplication by a positive element strictly preserve order. Assume also that whenever $a\le b$ in $R$, there is a $c\in R$ with $b=a+c$. Use the convention $x/0=0$.

Let $S$ be a finite subset of an index set $I$, and let $f,g:I\to R$ with $g(i)>0$ for every $i\in S$. Then

$$
\frac{\left(\sum_{i\in S}f(i)\right)^2}{\sum_{i\in S}g(i)}
\le \sum_{i\in S}\frac{f(i)^2}{g(i)}.
$$

For $S=\varnothing$ both sides are zero.

## Sources

- The Mathlib Community, *Mathlib* at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, [`Finset.sq_sum_div_le_sum_sq_div`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Order/BigOperators/Ring/Finset.lean#L177-L190).
- The Mathlib Community, *Mathlib* at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, [`Semifield`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Field/Defs.lean#L159-L168), [`GroupWithZero`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/GroupWithZero/Defs.lean#L216-L220), [`IsStrictOrderedRing`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Order/Ring/Defs.lean#L72-L76) and [`ExistsAddOfLE`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Order/Monoid/Unbundled/ExistsOfLE.lean#L27-L29).
