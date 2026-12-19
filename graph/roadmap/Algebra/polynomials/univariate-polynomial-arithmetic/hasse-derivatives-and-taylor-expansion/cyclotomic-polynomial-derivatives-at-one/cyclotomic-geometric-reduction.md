# Möbius reduction of cyclotomic logarithmic derivatives to geometric sums

For an integer $n\ge 2$ let $\Phi_n(X)$ be the monic polynomial with the primitive complex $n$th roots of unity as its simple roots and no others. For $d\ge 1$ put $P_d(X)=\sum_{a=0}^{d-1}X^a$. Write $L_k(f)$ for the $(k-1)$st ordinary derivative of $f'/f$.

For every integer $k\ge 1$ the following identity holds in $\mathbb C(X)$:

$$
L_k(\Phi_n)=\sum_{d\mid n}\mu(n/d)L_k(P_d),
$$

where the sum uses positive divisors and $\mu$ is the Möbius function. Both sides can be evaluated at $1$: $P_d(1)=d$ and $\Phi_n(1)\ne 0$.

## Depends on

- [Cyclotomic polynomial via the primitive complex roots](../../../../../FieldTheory/galois-theory/kummer-theory-and-cyclotomic-extensions/cyclotomic-and-kummer-extensions/cyclotomic-polynomial.md)
- [Polynomials in one variable](../../polynomial-ring.md)
- [Higher logarithmic derivatives of a nonzero rational function](higher-logarithmic-derivative.md)
- [Möbius function](../../../../../NumberTheory/arithmetic-functions/multiplicative-functions/mobius-and-von-mangoldt-functions/m-bius-inversion-for-arithmetic-functions/mobius-function.md)

## Proof depends on

- The factorization of the geometric sum into cyclotomic polynomials (`Polynomial.prod_cyclotomic_eq_geom_sum` in Mathlib).
- [Logarithmic derivative of a product](../../../../../Analysis/complex-analysis/cauchy-theory/isolated-singularities-laurent-series-and-residues/argument-principle/logarithmic-derivative-of-a-product.md)
- [Möbius inversion for divisor sums](../../../../../NumberTheory/arithmetic-functions/multiplicative-functions/mobius-and-von-mangoldt-functions/m-bius-inversion-for-arithmetic-functions/mobius-inversion.md)

## Sources

- A. Herrera-Poyatos and P. Moree, [*Coefficients and higher order derivatives of cyclotomic polynomials: old and new*](https://doi.org/10.1016/j.exmath.2019.07.003), *Expositiones Mathematicae* **39** (2021), no. 3, 309–343. Locations in [arXiv:1805.05207v2](https://arxiv.org/pdf/1805.05207v2): §2.2, (2.2)–(2.4) and Lemma 2.2, p. 5; §3, (3.2), p. 10.
