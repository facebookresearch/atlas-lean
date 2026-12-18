# Reconstructing a polynomial from its weighted components

Let $R$ be a commutative semiring with identity, $I$ a set of variables, $D$ an additive commutative monoid and $w:I\to D$ a choice of weights. For $p\in R[X_i\mid i\in I]$, denote by $P_d(p)$ the part of $p$ of weight $d$. Summing the nonzero components gives back the original polynomial:

$$\sum_{d\in D}P_d(p)=p.$$

The sum is over a finitely supported family, not an infinite series. For $p=0$ there are no nonzero components and the sum is empty.

## Sources

- A. Altman and S. Kleiman, [*A Term of Commutative Algebra*](https://web.mit.edu/18.705/www/13Ed.pdf), 1 September 2013, (20.21), p. 122, for decomposition of an element of a graded module with nonnegative integer degrees into its homogeneous components. The pinned formula allows monoid-valued weights over a commutative semiring.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [MvPolynomial.sum_weightedHomogeneousComponent](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/MvPolynomial/WeightedHomogeneous.lean#L445 "MvPolynomial.sum_weightedHomogeneousComponent").
