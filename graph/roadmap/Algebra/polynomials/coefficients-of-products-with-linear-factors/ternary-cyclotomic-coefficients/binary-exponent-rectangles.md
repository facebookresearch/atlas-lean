# Two rectangles of exponents for a binary cyclotomic polynomial

Let $p<q$ be primes and $A,B$ positive integers with $Ap+Bq=pq+1$. For the cyclotomic polynomial $\Phi_{pq}\in\mathbb Z[X]$ one has

$$
\Phi_{pq}(X)=
\sum_{u=0}^{A-1}\sum_{v=0}^{B-1}X^{pu+qv}
-\sum_{u=A}^{q-1}\sum_{v=B}^{p-1}X^{pu+qv-pq}.
$$

The exponents in these two sums are nonnegative and pairwise distinct, including across the two sums.

## Depends on

- [Prime number](../../../../NumberTheory/primes-primality/prime-number.md)
- [Polynomials in one variable](../../univariate-polynomial-arithmetic/polynomial-ring.md)
- [Degree and integrality of the cyclotomic polynomial](../../../../FieldTheory/galois-theory/kummer-theory-and-cyclotomic-extensions/cyclotomic-and-kummer-extensions/cyclotomic-polynomial-monic-integer-coefficients.md)

## Proof depends on

- [Factorization of $X^n-1$ into cyclotomic polynomials](../../../../FieldTheory/galois-theory/kummer-theory-and-cyclotomic-extensions/cyclotomic-and-kummer-extensions/x-pow-sub-one-eq-prod-cyclotomic.md) for $n=p,q,pq$
- Finite geometric sum identity (`geom_sum_mul_neg`) in $\mathbb Z[X]$
- [Chinese remainder theorem](../../../../RingTheory/commutative-rings/ideals-and-ideal-operations/operations-on-ideals/chinese-remainder-theorem-for-rings.md) for the ideals $(p)$ and $(q)$ in $\mathbb Z$, to distinguish exponents modulo $pq$

## Sources

- Mathlib at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [`geom_sum_mul_neg`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Ring/GeomSum.lean#L241 "geom_sum_mul_neg") for the finite geometric sum identity.

- P. Moree, [*Numerical semigroups, cyclotomic polynomials and Bernoulli numbers*](https://arxiv.org/pdf/1308.3972v2), *American Mathematical Monthly* **121** (2014), 890–902. In arXiv:1308.3972v2, §2, equations (11) and (13), p. 4, identify the polynomial for prime indices. Section 2.1, equation (14) and the sentence after it, p. 4, give the two sums and distinctness, with $A,B$ denoted by $\rho,\sigma$. See also Lemma 1 and the residue diagram on p. 5.
