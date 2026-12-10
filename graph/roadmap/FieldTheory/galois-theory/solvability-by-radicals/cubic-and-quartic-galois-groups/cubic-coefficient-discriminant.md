# The discriminant of a cubic from its coefficients

Let $R$ be a commutative ring with identity and let $f=aX^3+bX^2+cX+d\in R[X]$ have degree three. Its polynomial discriminant is

$$
\operatorname{disc}(f)=b^2c^2-4ac^3-4b^3d-27a^2d^2+18abcd.
$$

## Sources

- J. S. Milne, [*Fields and Galois Theory*](https://www.jmilne.org/math/CourseNotes/FT.pdf), v5.10 (September 2022), Chapter 4, p. 48, the displayed general monic cubic calculation after Corollary 4.2. This source gives the field case with leading coefficient one, not the formula for degree-three polynomials over arbitrary commutative rings.
- Mathlib: [Polynomial.discr_of_degree_eq_three](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Polynomial/Resultant/Basic.lean#L1014 "Polynomial.discr_of_degree_eq_three").
