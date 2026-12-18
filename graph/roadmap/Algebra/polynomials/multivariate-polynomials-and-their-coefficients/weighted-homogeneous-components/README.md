# Weighted homogeneous components

Let $R$ be a commutative semiring with identity, $I$ a set of variables, $D$ an additive commutative monoid and $w:I\to D$ a choice of weights. For a finitely supported exponent vector $a:I\to\mathbb N$, write $W(a)=\sum_{i\in I}a_i w(i)$, where $a_i w(i)$ means repeated addition. For $d\in D$, the **weighted component projection** $P_d$ is the $R$-linear endomorphism of $R[X_i\mid i\in I]$ that keeps the monomials with $W(a)=d$, with their original coefficients, and discards all other monomials.

## Idea

Grouping a polynomial’s monomials by their total weight produces one polynomial for each weight. A fixed polynomial has only finitely many nonzero pieces, independently of whether an entire weight space is finitely generated.

Related reading: [Finite weighted Homogeneous Submodule](../../../../RingTheory/syzygies-and-resolutions/hilbert-series-of-graded-modules/multigraded-hilbert-series/finite-weighted-homogeneous-submodule.md), [Iterated partial derivatives of a homogeneous polynomial](../partial-derivatives-of-homogeneous-polynomials/iterate-pderiv.md), [Homogeneity from scaling on the integer grid](../is-homogeneous-of-forall-eval-int-cast-m.md), [Testing membership in a homogeneous ideal by degree](../../../../RingTheory/commutative-rings/homogeneous-ideals-and-their-radicals/componentwise-membership.md).

## Statements

- [Projection onto a single weighted component](component-projection.md)
- [Homogeneity for a choice of variable weights](weighted-homogeneity.md) — characterizes a polynomial supported in one weight.
- [A nonzero homogeneous polynomial has only one weight](uniqueness-of-weight.md) — distinguishes the behavior of nonzero homogeneous polynomials from zero.
- [Homogeneous weights add under multiplication](weight-of-a-product.md) — relates the grading to multiplication.
- [Coefficients of a weighted component](coefficient-test.md) — specifies exactly which monomials survive the projection.
- [Only finitely many weighted components of a polynomial are nonzero](finite-component-support.md) — ensures the decomposition of a polynomial has finite support.
- [Reconstructing a polynomial from its weighted components](reconstruction.md) — recovers the polynomial from its projected pieces.
- [Finite generation of a positive-weight polynomial piece](finite-generation-of-a-weight-piece.md) — adds the finiteness and positivity hypotheses needed for a module-level conclusion.

## Sources

- M. Reid, [*MA4J8 Commutative Algebra*, lectures 12–13](https://mreid.warwick.ac.uk/MA4J8/Lect12-14.txt), 2021–22 course notes, lines 30–43, and lines 111–127, for nonnegative gradings, positive variable weights and finiteness of an entire piece in the stated ring setting.
- A. Altman and S. Kleiman, [*A Term of Commutative Algebra*](https://web.mit.edu/18.705/www/13Ed.pdf), 1 September 2013, (20.1), p. 116, and (20.21), p. 122, for multiplication of graded pieces with nonnegative integer degrees and the finite homogeneous decomposition of each element. The broader semiring and monoid formulations are the pinned Mathlib results on the individual pages.
