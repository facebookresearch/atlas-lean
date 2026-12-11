# Projection onto a single weighted component

Let $R$ be a commutative semiring with identity, $I$ a set of variables, $D$ an additive commutative monoid and $w:I\to D$ a choice of weights. For a finitely supported exponent vector $a:I\to\mathbb N$, write $W(a)=\sum_{i\in I}a_i w(i)$, where $a_i w(i)$ means repeated addition. For $d\in D$, the **weighted component projection** $P_d$ is the $R$-linear endomorphism of $R[X_i\mid i\in I]$ that keeps the monomials with $W(a)=d$, with their original coefficients, and discards all other monomials.

## Sources

- A. Altman and S. Kleiman, [*A Term of Commutative Algebra*](https://web.mit.edu/18.705/www/13Ed.pdf), 1 September 2013, (20.21), p. 122, for taking one component of an element of a graded module. Reid’s integer-weight monomial calculation underlies the ordinary weighted polynomial case; the pinned linear map uses arbitrary additive commutative monoid weights.
- M. Reid, [*MA4J8 Commutative Algebra*, lectures 12–13](https://mreid.warwick.ac.uk/MA4J8/Lect12-14.txt), 2021–22 course notes, “Hilbert series”, lines 120–127, for the positive integer weight of a monomial.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [MvPolynomial.weightedHomogeneousComponent](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/MvPolynomial/WeightedHomogeneous.lean#L375 "MvPolynomial.weightedHomogeneousComponent").
