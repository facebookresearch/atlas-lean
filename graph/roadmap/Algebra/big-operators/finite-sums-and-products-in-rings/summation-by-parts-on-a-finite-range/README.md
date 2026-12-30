# Summation by parts on a finite range

Let $R$ be a ring, $M$ a left $R$-module, $f:\mathbb N\to R$ and $g:\mathbb N\to M$. Write $G(k)=\sum_{0\le i<k}g(i)$. For every $n\in\mathbb N$,

$$
\sum_{0\le i<n} f(i)\cdot g(i)=f(n-1)\cdot G(n)-\sum_{0\le i<n-1}(f(i+1)-f(i))\cdot G(i+1).
$$

The dot is scalar multiplication. Subtraction in the natural index $n-1$ stops at zero; an empty sum is zero.

## Idea

Write $g(i)=G(i+1)-G(i)$ and shift the index in one of the resulting sums. At each interior index the two coefficients combine into a difference of consecutive $f$ values. The unmatched endpoint produces the boundary term.

Source: Mathlib, [`Finset.sum_range_by_parts`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/BigOperators/Module.lean#L60 "Finset.sum_range_by_parts").

## Statements

- [Summation by parts on a finite range](statement.md)
