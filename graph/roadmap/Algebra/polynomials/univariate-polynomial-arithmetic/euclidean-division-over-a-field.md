# Degree gives Euclidean division over a field

Let $F$ be a field. The polynomial ring $F[X]$ is a Euclidean domain with size measured by degree. Dividing a polynomial $f$ by a nonzero polynomial $g$ gives a quotient $q$ and a remainder $r$ satisfying

$$
f=gq+r,\qquad r=0\ \text{or}\ \deg r<\deg g.
$$

The degree comparison is well founded, and multiplying a nonzero polynomial by another nonzero polynomial does not decrease its degree.

## Remarks

The formal degree comparison puts the zero polynomial below every nonzero polynomial. Division by zero has quotient zero and [remainder equal to the dividend](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/EuclideanDomain/Defs.lean#L149 "EuclideanDomain.mod_zero"); the strict remainder bound is only for division by a nonzero polynomial.

## Sources

- J. S. Milne, [*Fields and Galois Theory*](https://www.jmilne.org/math/CourseNotes/FT.pdf), v5.10, September 2022, Chapter 1, §1.6, p. 10, for polynomial division and its Euclidean function.
- Keith Conrad, [*Remarks about Euclidean Domains*](https://kconrad.math.uconn.edu/blurbs/ringtheory/euclideanrk.pdf), PDF dated March 3, 2024, §1, Definition 1.1 and the polynomial example directly following it, p. 1.
- Mathlib: [the Euclidean structure with the degree comparison](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Polynomial/FieldDivision.lean#L357 "Polynomial.instEuclideanDomain").
