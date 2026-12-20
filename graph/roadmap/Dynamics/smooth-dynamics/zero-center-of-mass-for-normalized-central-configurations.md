# A normalized planar central configuration has center of mass at the origin

Let $n\ge 2$ be an integer. For any normalized planar central configuration $(q_1,\ldots,q_n)$ with positive real masses $m_1,\ldots,m_n$, the position vectors satisfy

$$
\sum_{i=1}^n m_i q_i=0\quad\text{in }\mathbb R^2.
$$

## Depends on

- [Normalized planar central configuration](normalized-planar-central-configuration.md)
- [Sum over a finite set](../../Algebra/big-operators/sums-and-products-over-finite-sets/sum.md)

## Proof depends on

- [Mutual distances](../../Analysis/ordinary-differential-equations/hyperbolic-motions-in-the-n-body-problem/r.md): the two orders of a pair have the same distance by `norm_sub_rev`.
- `Finset.smul_sum` and `Finset.sum_comm` for distributing the masses and interchanging the two finite indices in the cancellation argument.

## Sources

- Alain Albouy and Vadim Kaloshin, *Finiteness of central configurations of five bodies in the plane*, Annals of Mathematics 176 (2012), 535–588, [§2, center of mass identity following (3), p. 539](https://annals.math.princeton.edu/wp-content/uploads/annals-v176-n1-p10-p.pdf#page=5).
- Mathlib, [`norm_sub_rev`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Normed/Group/Basic.lean#L68-L71), [`Finset.smul_sum`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/BigOperators/GroupWithZero/Action.lean#L56-L59) and [`Finset.sum_comm`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/BigOperators/Group/Finset/Sigma.lean#L119-L122).
