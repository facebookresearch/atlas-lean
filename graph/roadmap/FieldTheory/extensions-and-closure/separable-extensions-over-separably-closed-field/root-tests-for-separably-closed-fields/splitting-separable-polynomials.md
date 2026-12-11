# Separably closed field

A field $k$ is **separably closed** if every separable polynomial in $k[X]$ splits over $k$. Here a polynomial is separable if it and its formal derivative are relatively prime, and splitting over $k$ means it can be written as a scalar times a product of linear factors over $k$. A nonzero constant uses the empty product. The condition is on separable polynomials, not on all polynomials.

## Sources

- J. S. Milne, [*Fields and Galois Theory*](https://www.jmilne.org/math/CourseNotes/FT.pdf), v5.10 (September 2022), Definition 6.9(a), p. 91, for the splitting of nonconstant separable polynomials.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [IsSepClosed](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/FieldTheory/IsSepClosed.lean#L64 "IsSepClosed").
