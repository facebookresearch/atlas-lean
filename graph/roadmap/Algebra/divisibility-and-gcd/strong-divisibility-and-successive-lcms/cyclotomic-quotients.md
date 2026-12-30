# Cyclotomic polynomials as successive monic lcm quotients

In $\mathbb Z[X]$, let $L_n$ be the monic least common multiple of $X^1-1,X^2-1,\ldots,X^n-1$, for each integer $n\ge1$. Write $\Phi_n$ for the $n$th cyclotomic polynomial. Then

$$\Phi_1=X-1,\qquad \Phi_n=\frac{L_n}{L_{n-1}}\quad(n\ge2).$$

The quotient is exact in $\mathbb Z[X]$. Taking monic representatives fixes the unit ambiguity of a polynomial lcm.

## Depends on

- [Successive quotients of prefix least common multiples](prefix-lcm-quotients.md)
- [Polynomials in one variable over a semiring](../../polynomials/univariate-polynomial-arithmetic/polynomial-ring.md)
- [Cyclotomic polynomials by change of coefficients](../../polynomials/reciprocal-0-1-polynomials/littlewood-divisors-with-newman-multiples/cyclotomic-polynomial-by-change-of-coefficients.md)

## Proof depends on

- [The factorization of $X^n-1$ into cyclotomic polynomials](../../../FieldTheory/galois-theory/kummer-theory-and-cyclotomic-extensions/cyclotomic-and-kummer-extensions/x-pow-sub-one-eq-prod-cyclotomic.md)
- [Monicity and integrality of $\Phi_n$](../../../FieldTheory/galois-theory/kummer-theory-and-cyclotomic-extensions/cyclotomic-and-kummer-extensions/cyclotomic-polynomial-monic-integer-coefficients.md)
- [A complex root of unity of order $n$](../../../LinearAlgebra/special-matrices/circulant-matrices/the-fourier-matrix/zeta-is-primitive-root.md)
- [Irreducibility of the cyclotomic polynomials over the rationals](../../../FieldTheory/galois-theory/kummer-theory-and-cyclotomic-extensions/cyclotomic-and-kummer-extensions/cyclotomic-irreducible-over-rationals.md)
- [Unique factorization in a polynomial ring over a unique factorization domain](../../../RingTheory/factorization-domains/factorization-in-polynomial-rings/polynomial-ring-over-a-ufd-is-a-ufd.md)
- [Divisibility by a primitive polynomial over the fraction field and over the ring](../../../RingTheory/factorization-domains/factorization-in-polynomial-rings/primitive-divisor-over-the-fraction-field.md)
- [The universal property of a finite least common multiple](../the-universal-property-of-a-finite-least-common/statement.md)
- [Associated monic polynomials are equal](../../polynomials/univariate-polynomial-arithmetic/associated-monic-polynomials-are-equal.md)

## Related results

- [The prefix lcm criterion for strong divisibility](reconstruction.md)
- [The unique divisor factors of a strong divisibility sequence](unique-divisor-factors.md)
- [Factorization into composed cyclotomic polynomials](../../../NumberTheory/algebraic-number-theory/cyclotomic-fields/prime-divisor-bounds-for-cyclotomic-values/x-pow-sub-one-eq-mul-prod-cyclotomic-com.md)

## Sources

- Ordowski’s observation as presented in Andrzej Nowicki, [*Strong divisibility and lcm-sequences*](https://arxiv.org/pdf/1310.2416v1), arXiv:1310.2416v1 (9 October 2013), §2, Corollary 2.2, p. 5; see also the introduction, p. 1. Published in *American Mathematical Monthly* 122 (2015), 958–966, [doi:10.4169/amer.math.monthly.122.10.958](https://doi.org/10.4169/amer.math.monthly.122.10.958).
