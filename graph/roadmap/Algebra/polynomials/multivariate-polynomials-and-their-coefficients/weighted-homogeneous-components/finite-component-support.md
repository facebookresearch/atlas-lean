# Only finitely many weighted components of a polynomial are nonzero

Let $R$ be a commutative semiring with identity, $I$ a set of variables, $D$ an additive commutative monoid and $w:I\to D$ a choice of weights. For any $p\in R[X_i\mid i\in I]$, let $P_d(p)$ be the sum of its terms of weight $d$. The set

$$\{d\in D\mid P_d(p)\ne 0\}$$

is finite. The variable set and the degree monoid may both be infinite, and the weights need not be positive.

## Sources

- A. Altman and S. Kleiman, [*A Term of Commutative Algebra*](https://web.mit.edu/18.705/www/13Ed.pdf), 1 September 2013, (20.21), p. 122, for finiteness of the nonzero components of an element in a graded module with nonnegative integer degrees. The pinned theorem is about one polynomial at a time and allows arbitrary additive commutative monoid degrees.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [MvPolynomial.weightedHomogeneousComponent_finsupp](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/MvPolynomial/WeightedHomogeneous.lean#L433 "MvPolynomial.weightedHomogeneousComponent_finsupp").
