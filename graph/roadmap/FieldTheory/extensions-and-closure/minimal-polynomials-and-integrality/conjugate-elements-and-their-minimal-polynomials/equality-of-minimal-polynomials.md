# Conjugacy by equality of minimal polynomials

Let $R$ be a commutative ring with identity and $A$ a unital $R$-algebra, not necessarily commutative. Write $m_x\in R[X]$ for the chosen minimal polynomial of $x\in A$: a monic polynomial of least degree annihilating $x$ when $x$ is integral over $R$, and the zero polynomial otherwise. The **conjugate-root relation over $R$** is defined by

$$x\sim_R y\quad\Longleftrightarrow\quad m_x=m_y.$$

No integrality assumption is part of this definition. In particular the comparison uses the same zero-polynomial convention for both arguments.

## Sources

- J. S. Milne, [*Fields and Galois Theory*](https://www.jmilne.org/math/CourseNotes/FT.pdf), v5.10 (September 2022), Remark 3.14, p. 39 (Galois as defined in 3.9, p. 37), for the interpretation by roots of a minimal polynomial in a finite Galois field extension only. The definition for arbitrary algebras and the zero-polynomial convention are from the pinned source.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [IsConjRoot](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/FieldTheory/Minpoly/IsConjRoot.lean#L52 "IsConjRoot").
