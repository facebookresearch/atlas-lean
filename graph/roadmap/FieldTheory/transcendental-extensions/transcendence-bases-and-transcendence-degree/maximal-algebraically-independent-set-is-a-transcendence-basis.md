# A maximal algebraically independent set is a transcendence basis

Let $\Omega$ be a field containing a field $F$, and let $A \subseteq \Omega$ be algebraically independent over $F$ and
maximal with this property: no subset of $\Omega$ that strictly contains $A$ is algebraically independent over $F$.
Then $A$ is a transcendence basis for $\Omega$ over $F$.

## Remarks

For a subset of a commutative algebra over a commutative ring, [isTranscendenceBasis_iff_maximal](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/AlgebraicIndependent/Defs.lean#L176 "isTranscendenceBasis_iff_maximal") states that the family indexed by that subset is a transcendence basis exactly when the subset is maximal among the algebraically independent subsets.

## Sources

- J. S. Milne, *Fields and Galois Theory*, version 5.10 (September 2022), Chapter 9 (Transcendental Extensions),
  Proposition 9.12, p. 116, <https://www.jmilne.org/math/CourseNotes/FT.pdf>.
