# A finite sum from its running totals

Let $M$ be an additive commutative monoid with identity $0$. Let
$f,s:\mathbb N\to M$ and $n\in\mathbb N$, with $0\in\mathbb N$.
Suppose $s(0)=0$ and

$$
s(i+1)=s(i)+f(i)\qquad(0\le i<n).
$$

Then

$$
\sum_{i=0}^{n-1} f(i)=s(n).
$$

At $n=0$ the sum is empty and the step condition is vacuous. There is
no condition on the recurrence beyond the indicated range.

## Sources

- Mathlib, [`Finset.sum_range_induction`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/BigOperators/Group/Finset/Basic.lean#L646-L658), the additive version of `Finset.prod_range_induction`.
