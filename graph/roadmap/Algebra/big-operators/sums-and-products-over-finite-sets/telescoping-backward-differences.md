# Telescoping a sum of backward differences

Let $A$ be an abelian group written additively, let $u:\mathbb N\to A$ and let $n$ be a nonnegative integer. Then

$$
\sum_{i=0}^{n-1}\bigl(u(i)-u(i+1)\bigr)=u(0)-u(n).
$$

For $n=0$ the sum is empty.

## Sources

- [Mathlib, `Finset.sum_range_sub'`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/BigOperators/Group/Finset/Basic.lean#L933-L936), the additive version of `Finset.prod_range_div'`.
