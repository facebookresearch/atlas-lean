# Sparse coefficient bounds from Mahler measure

When only a few exponents are listed, a coefficient bound need not grow with the gaps between them. Akhtari and Vaaler index the bound by the position of the term in the list.

- [Bounding a coefficient by its position among the listed powers](sparse-mahler-coefficient-induction.md)

The classical degree bound uses $\binom{d}{r}$ for the coefficient of $X^r$ in degree $d$. Akhtari and Vaaler credit Dobrowolski and Smyth with an earlier estimate in terms of the number of monomials.

## Measure on the unit circle

- [Multiplicative Mahler measure of a complex polynomial](multiplicative-measure-on-the-circle.md)
- [Mahler measure of a product](measure-of-a-product.md)
- [Logarithmic Mahler measure of a monomial](logarithmic-mean-of-a-monomial.md)
- [Mahler measure of a linear expression](measure-of-a-linear-expression.md)

## Reversal and differentiation

- [Coefficient reflection with a prescribed upper index](reflection-through-a-listed-exponent.md)
- [Evaluating a reflected polynomial at an inverse](reflection-at-an-inverse.md)
- [Reversing an interval by reflection](reflection-of-an-interval-integral.md)
- [Formal derivative of a coefficient times a power](derivative-of-a-single-term.md)
- [Formal differentiation of a finite sum](derivative-of-a-finite-sum.md)
- [Binomial coefficients at complementary indices](binomial-coefficients-at-complementary-indices.md)

## Sources

- S. Akhtari and J. D. Vaaler, [*Lower bounds for Mahler measure that depend on the number of monomials*](https://arxiv.org/pdf/1810.12413v1), arXiv:1810.12413v1, (1.2)–(1.3), p. 1, the historical comparison preceding Theorem 1.1 and (1.4)–(1.6), p. 2, and §2, pp. 4–5.
- Journal edition: [*International Journal of Number Theory* **15** (2019), no. 7, 1425–1436](https://doi.org/10.1142/S1793042119500805) (not read; unverified).
- Mathlib: [Polynomial.mahlerMeasure_eq_leadingCoeff_mul_prod_roots](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Polynomial/MahlerMeasure.lean#L226 "Polynomial.mahlerMeasure_eq_leadingCoeff_mul_prod_roots") for the root product and [Polynomial.norm_coeff_le_choose_mul_mahlerMeasure](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Polynomial/MahlerMeasure.lean#L364 "Polynomial.norm_coeff_le_choose_mul_mahlerMeasure") for the degree bound only.
