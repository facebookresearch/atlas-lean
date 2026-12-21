# Hilbert’s three-square theorem for ternary quartics

Let $f\in\mathbb R[x,y,z]$ be homogeneous of degree four: every monomial with nonzero coefficient has total degree four. Suppose $f(a,b,c)\ge 0$ for every $(a,b,c)\in\mathbb R^3$. Then there are homogeneous quadratic forms $q_1,q_2,q_3\in\mathbb R[x,y,z]$ such that, as a polynomial identity,

$$
f=q_1^2+q_2^2+q_3^2.
$$

Zero summands are allowed. The hypothesis includes quartics that are strictly positive away from the origin as well as those with a nontrivial real zero. This existence theorem is due to David Hilbert (1888); the proof route recorded here follows Powers, Reznick, Scheiderer and Sottile, and Pfister and Scheiderer give an alternate elementary proof.

## Depends on

- [Multivariate polynomials over a commutative semiring](../../../polynomials/multivariate-polynomials-and-their-coefficients/polynomial-coefficient-tests/polynomials-with-an-arbitrary-variable-set.md)
- [Finite sums of squares](../../../rings-and-fields/sums-of-squares-and-orderable-fields/sum-of-squares.md), here with three squares of homogeneous quadratics.
- A quadratic form is homogeneous of degree two. The zero polynomial is homogeneous of every degree.

## Proof depends on

- [Density of nonnegative quartics with smooth complex curve](density-of-smooth-nonnegative-quartics.md), for approximation within the cone of nonnegative forms.
- [Three-square representations of a smooth nonnegative quartic](three-square-classes-for-smooth-quartics.md), for existence on the smooth locus.
- [Closedness of sums with bounded square length](closedness-of-bounded-square-length.md), with $r=3$ and $P=\{(a,b,c)\in\mathbb R_{\ge0}^3:a+b+c=2\}$.
- [Closure of a subset](../../../../Topology/topological-spaces/open-and-closed-sets/closure-of-subset.md)

## Related results

- [Four orthogonal classes of three-square representations](../four-classes-of-quartic-square-representations/four-orthogonal-classes.md) studies equivalence of representations under additional hypotheses; those hypotheses are not needed for existence.

## Sources

- Victoria Powers, Bruce Reznick, Claus Scheiderer and Frank Sottile, [*A new approach to Hilbert’s theorem on ternary quartics*](https://comptes-rendus.academie-sciences.fr/mathematique/item/10.1016/j.crma.2004.09.014.pdf), *C. R. Acad. Sci. Paris, Ser. I* 339 (2004), 617–620, abstract, p. 617, and §1, p. 618, for Hilbert’s theorem, density and Theorem 1.1; §3 and reference [4], p. 620, for the conclusion in the smooth case and the attribution to 1888.
- Lynn Chua, Daniel Plaumann, Rainer Sinn and Cynthia Vinzant, [*Gram Spectrahedra*](https://arxiv.org/pdf/1608.00234v3), arXiv:1608.00234v3 (2 May 2018), §1, p. 3, for the scaled simplex; Proposition 3.11(a), p. 13, for closedness; §4.3, p. 18, for the ternary quartic theorem. The [arXiv record](https://arxiv.org/abs/1608.00234v3) lists *Contemporary Mathematics* 697 (2017), 81–105.
- Mathlib, [`MvPolynomial.isHomogeneous_zero`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/MvPolynomial/Homogeneous.lean#L161-L162 "MvPolynomial.isHomogeneous_zero") for the zero polynomial and [`closure_minimal`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/Closure.lean#L199-L200 "closure_minimal") for inclusion of a closure in a closed superset.
- For the alternate elementary proof cited in the statement: Albrecht Pfister and Claus Scheiderer, [*An elementary proof of Hilbert’s theorem on ternary quartics*](https://doi.org/10.1016/j.jalgebra.2012.07.042), *J. Algebra* 371 (2012), 1–25 (not read; unverified). The authors’ [arXiv:1009.3144v1](https://arxiv.org/pdf/1009.3144v1) describes the alternate proof: introduction, pp. 1, 3–4; Proposition 2.4, p. 7; Lemmas 3.1 and 3.6, pp. 10–11; §9.2, p. 25.
