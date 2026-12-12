# Recognizing an algebraic closure by splitting polynomials

Let $R$ be an integral domain and $K$ a field with a torsion-free $R$-algebra structure such that every element of $K$ is integral over $R$. If every monic irreducible polynomial in $R[X]$ splits over $K$ after its coefficients are mapped into $K$, then $K$ is an algebraic closure of $R$.

## Sources

- J. S. Milne, [*Fields and Galois Theory*](https://www.jmilne.org/math/CourseNotes/FT.pdf), v5.10 (September 2022), Chapter 1, Proposition 1.45, p. 25, for $R$ a field, $K$ algebraic over $R$ and every polynomial over $R$ splitting in $K$; the general statement is not in the source.
- Pinned Mathlib: [IsAlgClosure.of_splits](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/FieldTheory/IsAlgClosed/Basic.lean#L303 "IsAlgClosure.of_splits").
