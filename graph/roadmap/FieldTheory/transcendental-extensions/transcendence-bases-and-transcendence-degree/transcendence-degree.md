# Transcendence degree

Let $K/k$ be a field extension. The *transcendence degree* of $K$ over $k$, written $\operatorname{trdeg}_k(K)$, is
the cardinality of a transcendence basis of $K$ over $k$. It does not depend on the basis chosen, since transcendence
bases of $K$ over $k$ exist and any two have the same cardinality.

## Depends on

- [Transcendence basis](transcendence-basis.md)
- [Transcendence bases exist and any two have the same cardinality](transcendence-bases-exist-and-have-the-same-cardinality.md)

## Remarks

- Mathlib's [`Algebra.trdeg`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/AlgebraicIndependent/Basic.lean#L44 "Algebra.trdeg")
  is defined differently, for an algebra over a commutative ring, as the supremum of the cardinalities of its
  algebraically independent sets;
  [`IsTranscendenceBasis.cardinalMk_eq_trdeg`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/AlgebraicIndependent/TranscendenceBasis.lean#L421 "IsTranscendenceBasis.cardinalMk_eq_trdeg")
  shows that it is the cardinality of any transcendence basis when the ring is nontrivial and the algebra has no
  zero divisors.

## Sources

- The Stacks Project, Section 9.26 (Transcendence), Definition 9.26.4, Tag 030G,
  <https://stacks.math.columbia.edu/tag/030G> (read 10 December 2026; the tag last changed in commit 9cee969,
  23 January 2022).
- J. S. Milne, *Fields and Galois Theory*, version 5.10 (September 2022), Chapter 9 (Transcendental Extensions),
  paragraph after Theorem 9.13, p. 116, <https://www.jmilne.org/math/CourseNotes/FT.pdf>.
