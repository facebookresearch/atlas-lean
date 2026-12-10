# Uniqueness of quotient and remainder for a monic divisor

Over a ring $A$ with identity, let $g\in A[X]$ be monic, meaning its leading coefficient is $1$. Take $f,q,r\in A[X]$ with $f=gq+r$ and $\deg r<\deg g$, using $\deg 0=-\infty$. Then division of $f$ by the monic polynomial $g$ returns $q$ as quotient and $r$ as remainder. In particular two such decompositions cannot give different pairs. The displayed product places $g$ on the left; multiplication in $A$ need not commute.

## Remarks

For polynomials over a field, the [field quotient](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Polynomial/FieldDivision.lean#L334 "Polynomial.div_def") and [field remainder](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Polynomial/FieldDivision.lean#L337 "Polynomial.mod_def") are defined using monic division after scaling a nonzero divisor by the inverse of its leading coefficient.

## Sources

- Victor Shoup, [*A Computational Introduction to Number Theory and Algebra*](https://shoup.net/ntb/ntb-v2.pdf), Version 2, 2008, §7.2, Theorem 7.10, p. 178, uniqueness for a nonzero divisor with invertible leading coefficient over a commutative ring; this includes monic divisors.
- J. S. Milne, [*Fields and Galois Theory*](https://www.jmilne.org/math/CourseNotes/FT.pdf), v5.10, September 2022, Chapter 1, §1.6, p. 10, for the field case.
- Mathlib: [uniqueness for monic division over a ring](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Polynomial/Div.lean#L356 "Polynomial.div_modByMonic_unique").
