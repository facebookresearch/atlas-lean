# Kaplan's formula for a ternary cyclotomic coefficient

Let $2<p<q<r$ be primes. Write $a_d(i)=[X^i]\Phi_d(X)$ for the coefficient of the $d$th cyclotomic polynomial, zero above its degree. For every integer $k\ge 0$,

$$
a_{pqr}(k)=\sum_{m=0}^{p-1}\bigl(b_k(f_k(m))-b_k(f_k(m+q))\bigr).
$$

Here $f_k(j)$ is the least nonnegative residue of $r^{-1}(k-j)$ modulo $pq$. For $0\le i<pq$, the weight $b_k(i)$ is $a_{pq}(i)$ if $ri\le k$ and zero otherwise.

## Depends on

- [Prime number](../../../../NumberTheory/primes-primality/prime-number.md)
- [Residues and cutoff weights in Kaplan's formula](kaplan-cutoff.md)
- [Polynomial coefficients](../../univariate-polynomial-arithmetic/polynomial-ring.md)
- [Degree and integrality of the cyclotomic polynomial](../../../../FieldTheory/galois-theory/kummer-theory-and-cyclotomic-extensions/cyclotomic-and-kummer-extensions/cyclotomic-polynomial-monic-integer-coefficients.md)

## Proof depends on

- [Cyclotomic substitution at a prime exponent coprime to the index](../../../../NumberTheory/algebraic-number-theory/cyclotomic-fields/cyclotomic-prime-substitution.md) for index $pq$ and exponent $r$
- [Factorization of $X^n-1$ into cyclotomic polynomials](../../../../FieldTheory/galois-theory/kummer-theory-and-cyclotomic-extensions/cyclotomic-and-kummer-extensions/x-pow-sub-one-eq-prod-cyclotomic.md) for $n=p,q,pq$
- [Formal geometric series with zero constant coefficient](../../../../RingTheory/formal-power-series/majorants-convergence-and-coefficient-bounds/formal-geometric-series.md) for $X^{pq}$ over the discrete ring $\mathbb Z$
- Coefficients after substitution of $X^r$ (`Polynomial.coeff_expand`)
- Coefficient of a product of formal power series (`PowerSeries.coeff_mul`) for the expansion preceding Lemma 1

## Sources

- Mathlib at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [`Polynomial.coeff_expand`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Polynomial/Expand.lean#L90 "Polynomial.coeff_expand") for substitution and [`PowerSeries.coeff_mul`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/PowerSeries/Basic.lean#L245 "PowerSeries.coeff_mul") for the product coefficient.

- Y. Gallot and P. Moree, [*Neighboring ternary cyclotomic coefficients differ by at most one*](https://arxiv.org/pdf/0810.5496v1), *Journal of the Ramanujan Mathematical Society* **24** (2009), 235–248. Locations in arXiv:0810.5496v1: §3, p. 3, the product expansion immediately before Lemma 1 and equation (2) of that lemma, attributed there to Nathan Kaplan.
