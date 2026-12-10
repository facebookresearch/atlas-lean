# Uniqueness of an algebraic closure up to isomorphism

Let $L$ and $M$ be algebraic closures of the same field $F$. There exists a field isomorphism $L\to M$ whose restriction to $F$ agrees with the given embedding of $F$ in $M$. Uniqueness here concerns the isomorphism class, not the map.

## Remarks

The Mathlib construction also allows a commutative integral domain as base. Both closures are fields with torsion-free algebra structures over the base, and the isomorphism respects these structures.

## Sources

- The Stacks Project, *Fields*, [Lemma 9.10.6 (Tag 09GV)](https://stacks.math.columbia.edu/tag/09GV), revision 58aa52616ac4dd2abbe09658e4f090f126371076.
- J. S. Milne, [*Fields and Galois Theory*](https://www.jmilne.org/math/CourseNotes/FT.pdf), v5.10 (September 2022), Chapter 6, Theorem 6.6 and Warning 6.8, p. 90; the general embedding argument uses Zorn’s lemma.
- Pinned Mathlib: [IsAlgClosure.equiv](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/FieldTheory/IsAlgClosed/Basic.lean#L420 "IsAlgClosure.equiv").
