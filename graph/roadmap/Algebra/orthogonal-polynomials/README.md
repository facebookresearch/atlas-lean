# Orthogonal polynomials and polynomial sequences

Classical and combinatorial families of polynomials, their recurrences and generating functions, and orthogonality via Favard's theorem, J-fractions and Riordan arrays.

- [Arithmetic of diagonal Laguerre polynomials](diagonal-laguerre-polynomials/README.md)
- [Bessel polynomials](bessel-polynomials/README.md)
- [Catalan-type polynomials](catalan-type-polynomials/README.md)
- [Charlier polynomials](charlier-polynomials/README.md)
- [Two-weight recurrence coefficients](two-weight-recurrence-coefficients/README.md)
- [Chebyshev polynomials of the first kind](chebyshev-polynomials-of-the-first-kind/README.md)
- [Chebyshev polynomials of the second kind](chebyshev-polynomials-of-the-second-kind/README.md)
- [Dickson polynomials](dickson-polynomials/README.md)
- [Favard's theorem](favard-s-theorem/README.md)
- [Hermite polynomials and Gaussian derivatives](hermite-polynomials-and-gaussian-derivatives/README.md)
- [Kassel–Reutenauer polynomials](kassel-reutenauer-polynomials/README.md)
- [Signed discriminants of the Fibonacci and Lucas polynomials](signed-discriminants-of-fibonacci-and-lucas-polynomials.md)
- [Moment generating functions as J-fractions](moment-generating-functions-as-j-fractions/README.md)
- [Neighboring multiple orthogonal polynomials](neighboring-multiple-orthogonal-polynomials/README.md)
- [Polynomial sequences as bases](polynomial-sequences-as-bases/README.md)
- [Resultants and discriminants of adjacent Hermite combinations](quasi-hermite-resultants-and-discriminants/README.md)
- [Binomial theorem for rising factorials](asc-pochhammer-eval-add.md)
- [Rising factorial polynomials and their roots](rising-and-falling-factorial-polynomials/README.md)
- [Classical orthogonal polynomial family](classical-orthogonal-polynomial-family.md)
- [Coprimality of Fibonacci and Lucas polynomials](coprimality-of-fibonacci-and-lucas-polynomials.md)
- [Signed index reduction for Fibonacci and Lucas resultants](signed-index-reduction-for-polynomial-resultants.md)
- [Resultant of two Fibonacci polynomials](resultant-of-two-fibonacci-polynomials.md)
- [Resultant of two Lucas polynomials](resultant-of-two-lucas-polynomials.md)
- [Resultant of a Lucas polynomial and a Fibonacci polynomial](resultant-of-a-lucas-and-a-fibonacci-polynomial.md)
- [Meixner-type characterization of Riordan orthogonal polynomial arrays](riordan-coeff-orth-equiv.md)
- [Shifted Legendre polynomials](shifted-legendre-polynomials/README.md)
- [Cosine of a multiple angle via Chebyshev polynomials](cosine-of-a-multiple-angle-via-chebyshev-polynom/README.md)
- [Real roots of a Chebyshev polynomial](real-roots-of-a-chebyshev-polynomial/README.md)
- [The Chebyshev recurrence](the-chebyshev-recurrence/README.md)
- [Weighted orthogonality of Chebyshev polynomials](weighted-orthogonality-of-chebyshev-polynomials/README.md)

## Fibonacci and Lucas resultants

The [Fibonacci and Lucas polynomials](../../NumberTheory/linear-recurrences/fibonacci-polynomials/README.md)
are taken over $\mathbb Q$ with recurrence coefficients $x,1$. The resultant is the
[determinant](../../LinearAlgebra/determinants-and-matrix-identities/determinants-of-matrices/leibniz-formula/det-apply.md)
of the [Sylvester matrix](../polynomials/univariate-polynomial-arithmetic/resultants-linear-factors-and-polynomial-ideals/resultant-as-a-sylvester-determinant.md)
at the actual degrees, not its absolute value.

- Rigoberto Flórez, Robinson A. Higuita and Alexander Ramírez, [*The Resultant, the Discriminant, and the Derivative of Generalized Fibonacci Polynomials*](https://cs.uwaterloo.ca/journals/JIS/VOL22/Florez/florez23.pdf), *Journal of Integer Sequences* **22** (2019), Article 19.4.4, Fibonacci–Fibonacci, Lucas–Lucas and Lucas–Fibonacci entries of the resultant tables and the corresponding entries of the table of initial values and recurrences (not read; unverified).
- For the signed convention and the vanishing criterion over a field, see `Polynomial.resultant` and `Polynomial.resultant_eq_zero_iff` in Mathlib, `Mathlib/RingTheory/Polynomial/Resultant/Basic.lean` at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`.
