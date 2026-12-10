# Every algebraically independent set extends to a transcendence basis

Let $\Omega$ be a field containing a field $F$. Every subset $S$ of $\Omega$ that is algebraically independent over
$F$ is contained in a transcendence basis for $\Omega$ over $F$. In particular, $\Omega$ has a transcendence basis
over $F$.

## Depends on

- [Algebraically independent family](algebraically-independent-family.md)
- [Transcendence basis](transcendence-basis.md)

## Proof depends on

- [A maximal algebraically independent set is a transcendence basis](maximal-algebraically-independent-set-is-a-transcendence-basis.md)
- [Zorn's lemma](../../../Order/ordered-sets/zorns-lemma.md)

## Remarks

- Mathlib's [`exists_isTranscendenceBasis_superset`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/AlgebraicIndependent/TranscendenceBasis.lean#L49 "exists_isTranscendenceBasis_superset")
  proves the extension for algebras over commutative rings, with transcendence bases defined as maximal
  algebraically independent families.

## Sources

- J. S. Milne, *Fields and Galois Theory*, version 5.10 (September 2022), Chapter 9 (Transcendental Extensions),
  Theorem 9.13, p. 116, <https://www.jmilne.org/math/CourseNotes/FT.pdf>.
