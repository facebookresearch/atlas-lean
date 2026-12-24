# Cyclotomic polynomials as successive monic lcm quotients

In $\mathbb Z[X]$, let $L_n$ be the monic least common multiple of $X^1-1,X^2-1,\ldots,X^n-1$, for each integer $n\ge1$. Write $\Phi_n$ for the $n$th cyclotomic polynomial. Then

$$\Phi_1=X-1,\qquad \Phi_n=\frac{L_n}{L_{n-1}}\quad(n\ge2).$$

The quotient is exact in $\mathbb Z[X]$. Taking monic representatives fixes the unit ambiguity of a polynomial lcm.

## Depends on

- [Successive quotients of prefix least common multiples](prefix-lcm-quotients.md)
- [Polynomials in one variable over a semiring](../../polynomials/univariate-polynomial-arithmetic/polynomial-ring.md)
- [The cyclotomic polynomial $\Phi_n$ is monic of degree $\varphi(n)$ with integer coefficients](../../../FieldTheory/galois-theory/kummer-theory-and-cyclotomic-extensions/cyclotomic-and-kummer-extensions/cyclotomic-polynomial-monic-integer-coefficients.md): $\Phi_n$ is a monic polynomial in $\mathbb Z[X]$, so the equality is meant there.

## Proof depends on

- [The prefix lcm criterion for strong divisibility](reconstruction.md)
- [The unique divisor factors of a strong divisibility sequence](unique-divisor-factors.md)
- Nowicki, §2, p. 5, uses strong divisibility of the sequence $X^n-1$ in $\mathbb Z[X]$ and its factorization into the cyclotomic polynomials at the divisors of $n$. These identify the factors uniquely.

## Expansion

Formalize the monic-lcm description in Ordowski’s observation presented by Nowicki, Corollary 2.2 (p. 5).

## Related results

- [Factorization into composed cyclotomic polynomials](../../../NumberTheory/algebraic-number-theory/cyclotomic-fields/prime-divisor-bounds-for-cyclotomic-values/x-pow-sub-one-eq-mul-prod-cyclotomic-com.md)
- [Testing common multiples of a finite family](https://github.com/facebookresearch/atlas-lean/blob/1bba98a7ba73da6e8b99576cc09c9e87f14a0735/graph/roadmap/Algebra/divisibility-and-gcd/finite-lcms-and-rational-denominators/common-multiples.md)

## Sources

- Ordowski’s observation as presented in Andrzej Nowicki, [*Strong divisibility and lcm-sequences*](https://arxiv.org/pdf/1310.2416v1), arXiv:1310.2416v1 (9 October 2013), §2, Corollary 2.2, p. 5; see also the introduction, p. 1. Published in *American Mathematical Monthly* 122 (2015), 958–966, [doi:10.4169/amer.math.monthly.122.10.958](https://doi.org/10.4169/amer.math.monthly.122.10.958).
