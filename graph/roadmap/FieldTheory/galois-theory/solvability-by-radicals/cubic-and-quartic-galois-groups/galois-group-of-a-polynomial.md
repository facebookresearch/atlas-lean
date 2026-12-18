# Galois group of a polynomial

Given a polynomial $f\in F[X]$ over a field $F$, let $S$ be its splitting field over $F$. The Galois group of $f$ over $F$ is $\operatorname{Aut}_F(S)$: the group of field automorphisms of $S$ that fix $F$ pointwise.

## Sources

- J. S. Milne, [*Fields and Galois Theory*](https://www.jmilne.org/math/CourseNotes/FT.pdf), v5.10 (September 2022), Chapter 3, p. 44, paragraph introducing the polynomial Galois group for separable polynomials. The declaration defines the group for any polynomial, without a separability hypothesis.
- Mathlib: [Polynomial.Gal](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/FieldTheory/PolynomialGaloisGroup.lean#L55 "Polynomial.Gal").
