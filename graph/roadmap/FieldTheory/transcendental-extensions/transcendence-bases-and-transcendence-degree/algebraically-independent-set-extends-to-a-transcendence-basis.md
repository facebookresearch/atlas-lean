# Every algebraically independent set extends to a transcendence basis

Assume Zorn's lemma and let $\Omega/F$ be a field extension. Given an algebraically independent subset $S$ of $\Omega$ over $F$, one can choose a transcendence basis $B$ of $\Omega/F$ with $S\subseteq B$. In particular, the extension admits a transcendence basis.

## Remarks

- Mathlib's [`exists_isTranscendenceBasis_superset`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/AlgebraicIndependent/TranscendenceBasis.lean#L49 "exists_isTranscendenceBasis_superset")
  proves the extension for algebras over commutative rings, with transcendence bases defined as maximal
  algebraically independent families.

## Sources

- J. S. Milne, *Fields and Galois Theory*, version 5.10 (September 2022), Chapter 9 (Transcendental Extensions),
  Theorem 9.13, p. 116, <https://www.jmilne.org/math/CourseNotes/FT.pdf>.
