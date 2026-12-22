# Homogeneous weights add under multiplication

Let $R$ be a commutative semiring with identity, $I$ a set of variables, $D$ an additive commutative monoid and $w:I\to D$ a choice of weights. Let $p,q\in R[X_i\mid i\in I]$ be weighted homogeneous of degrees $d,e\in D$, respectively. Then $pq$ is weighted homogeneous of degree $d+e$: every monomial with nonzero coefficient in the product has this weight. The assertion also applies if $pq=0$; it does not assert that the product has a nonzero term.

## Sources

- A. Altman and S. Kleiman, [*A Term of Commutative Algebra*](https://web.mit.edu/18.705/www/13Ed.pdf), 1 September 2013, (20.1), p. 116, for multiplication of homogeneous pieces with nonnegative integer degrees in a graded ring. The pinned theorem uses monoid-valued weights and commutative semiring coefficients.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [MvPolynomial.IsWeightedHomogeneous.mul](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/MvPolynomial/WeightedHomogeneous.lean#L290 "MvPolynomial.IsWeightedHomogeneous.mul").
