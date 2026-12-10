# Uniqueness of quotient and remainder for a monic divisor

Let $A$ be a commutative ring with identity and let $g\in A[X]$ be nonzero and monic. Suppose $f=gq+r$ with $f,q,r\in A[X]$ and $\deg r<\deg g$, where $\deg 0=-\infty$. Monic division of $f$ by $g$ returns the pair $(q,r)$; no other pair satisfying these conditions is possible.

## Remarks

The [monic uniqueness rule](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Polynomial/Div.lean#L356 "Polynomial.div_modByMonic_unique") needs only a unital ring: the input identity has the divisor on the left of the quotient. It assumes a decomposition with the degree bound; it does not assert existence for an arbitrary divisor.

For polynomials over a field, the [field quotient](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Polynomial/FieldDivision.lean#L334 "Polynomial.div_def") and [field remainder](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Polynomial/FieldDivision.lean#L337 "Polynomial.mod_def") are defined using monic division after scaling a nonzero divisor by the inverse of its leading coefficient.

## Sources

- Victor Shoup, [*A Computational Introduction to Number Theory and Algebra*](https://shoup.net/ntb/ntb-v2.pdf), Version 2, 2008, §7.2, Theorem 7.10, p. 178, uniqueness for a nonzero divisor with invertible leading coefficient over a commutative ring; this includes monic divisors.
- J. S. Milne, [*Fields and Galois Theory*](https://www.jmilne.org/math/CourseNotes/FT.pdf), v5.10, September 2022, Chapter 1, §1.6, p. 10, for the field case.
- Mathlib: [uniqueness for monic division over a ring](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Polynomial/Div.lean#L356 "Polynomial.div_modByMonic_unique").
