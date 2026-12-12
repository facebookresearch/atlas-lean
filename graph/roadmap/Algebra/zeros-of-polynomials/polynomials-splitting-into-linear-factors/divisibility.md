# Testing divisibility by a split polynomial with root multiplicities

Let $F$ be a field and let $f,g\in F[X]$ both be nonzero. Assume that $f$ splits over $F$. Then $f$ divides $g$ if and only if, for every $a\in F$, the multiplicity of $a$ in $f$ is at most its multiplicity in $g$. A point that is not a root has multiplicity zero.

It is the proposed divisor $f$ that must split. Other factors of $g$ need not be linear.

## Sources

- Yan Tao, [*Polynomials II – Divisibility and Irreducibles*](https://circles.math.ucla.edu/circles/lib/data/Handout-3388-2949.pdf), UCLA Math Circle, 13 February 2022, §1, Problem 2, p. 1, for a single linear divisor over the complex numbers.
- J. S. Milne, [*Fields and Galois Theory*](https://www.jmilne.org/math/CourseNotes/FT.pdf), v5.10 (September 2022), §§1.6–1.7, p. 10, and p. 31, equation (4), for unique factorization over a field and multiplicities as exponents of linear factors. The multiset criterion for a possibly nonsplit dividend is the pinned theorem.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [Polynomial.Splits.dvd_iff_roots_le_roots](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Polynomial/Splits.lean#L605 "Polynomial.Splits.dvd_iff_roots_le_roots").
