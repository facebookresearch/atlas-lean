# A nonzero homogeneous polynomial has only one weight

Let $R$ be a commutative semiring with identity, $I$ a set of variables, $D$ an additive commutative monoid and $w:I\to D$ a choice of weights. Suppose $p\in R[X_i\mid i\in I]$ is nonzero. If all its nonzero monomials have weight $d$ and all have weight $e$, then $d=e$ in $D$. No ordering or cancellation law on $D$ is assumed.

## Sources

- M. Reid, [*MA4J8 Commutative Algebra*, lectures 12–13](https://mreid.warwick.ac.uk/MA4J8/Lect12-14.txt), 2021–22 course notes, “Graded ring”, lines 34–43, for uniqueness of homogeneous components in a nonnegatively integer-graded ring. The pinned statement singles out the degree of a nonzero weighted homogeneous polynomial.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [MvPolynomial.IsWeightedHomogeneous.inj_right](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/MvPolynomial/WeightedHomogeneous.lean#L241 "MvPolynomial.IsWeightedHomogeneous.inj_right").
