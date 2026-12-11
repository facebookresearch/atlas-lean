# Weighted homogeneous components

A weight on each variable determines a weight for every monomial. Grouping a polynomial’s terms by that weight gives one component for each degree. Two finiteness statements play different roles: a single polynomial has only finitely many nonzero components, while finite generation of a whole degree piece here uses finitely many variables and positive integer weights.

## Recognizing homogeneous polynomials

- [Homogeneity for a choice of variable weights](weighted-homogeneity.md)
- [A nonzero homogeneous polynomial has only one weight](uniqueness-of-weight.md)
- [Homogeneous weights add under multiplication](weight-of-a-product.md)

## Taking components and putting them back together

- [Projection onto a single weighted component](component-projection.md)
- [Coefficients of a weighted component](coefficient-test.md)
- [Only finitely many weighted components of a polynomial are nonzero](finite-component-support.md)
- [Reconstructing a polynomial from its weighted components](reconstruction.md)

## A finiteness result for a whole degree piece

- [Finite generation of a positive-weight polynomial piece](finite-generation-of-a-weight-piece.md)

## Related results

- [Iterated partial derivatives of a homogeneous polynomial](../partial-derivatives-of-homogeneous-polynomials/iterate-pderiv.md)
- [Homogeneity from scaling on the integer grid](../is-homogeneous-of-forall-eval-int-cast-m.md)
- [Testing membership in a homogeneous ideal by degree](https://github.com/facebookresearch/atlas-lean/blob/756084124bba2c6a555d837046908f321601849d/graph/roadmap/RingTheory/commutative-rings/homogeneous-ideals-and-their-radicals/componentwise-membership.md)
- [Multivariate polynomials over a commutative semiring](https://github.com/facebookresearch/atlas-lean/blob/af8911a76d44985706269e61c88ed8acae3cb2b1/graph/roadmap/Algebra/polynomials/multivariate-polynomials-and-their-coefficients/polynomial-coefficient-tests/polynomials-with-an-arbitrary-variable-set.md)

## Sources

- M. Reid, [*MA4J8 Commutative Algebra*, lectures 12–13](https://mreid.warwick.ac.uk/MA4J8/Lect12-14.txt), 2021–22 course notes, “Graded ring”, lines 30–43, and “Hilbert series”, lines 111–127, for nonnegative gradings, positive variable weights and finiteness of an entire piece in the stated ring setting.
- A. Altman and S. Kleiman, [*A Term of Commutative Algebra*](https://web.mit.edu/18.705/www/13Ed.pdf), 1 September 2013, (20.1), p. 116, and (20.21), p. 122, for multiplication of graded pieces with nonnegative integer degrees and the finite homogeneous decomposition of each element. The broader semiring and monoid formulations are the pinned Mathlib results on the individual pages.
