# Normal field extension

A field extension $E/F$ is *normal* if each $x\in E$ is algebraic over $F$ and its minimal polynomial over $F$ factors completely into linear factors over $E$. The minimal polynomial here is the monic polynomial of least degree over $F$ that vanishes at $x$.

## Remarks

Mathlib’s [normality condition](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/FieldTheory/Normal/Defs.lean#L34 "Normal") includes algebraicity; it tests splitting after mapping the coefficients from the base field into the extension field.

## Sources

- J. S. Milne, [*Fields and Galois Theory*](https://www.jmilne.org/math/CourseNotes/FT.pdf), v5.10 (September 2022), Chapter 3, Definition 3.7, p. 37; Chapter 1, “Algebraic and transcendental elements”, p. 18, for the minimal polynomial.
