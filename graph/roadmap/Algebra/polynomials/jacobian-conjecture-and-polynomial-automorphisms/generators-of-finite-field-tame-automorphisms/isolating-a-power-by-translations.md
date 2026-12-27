# Isolating a monomial by translating a power

Let $p$ be prime, $q=p^r$ with $r\ge1$ an integer, and regard $\mathbb F_p$ as the prime subfield of $\mathbb F_q$. Let $k,\ell$ be integers with $k\ge0$ and $kp\le\ell<kp+p$.

There are scalars $a_0,\ldots,a_{p-1}\in\mathbb F_p$ and a polynomial $R\in\mathbb F_q[Y]$ such that

$$
\sum_{i=0}^{p-1}a_i(Y+i)^{kp+p-1}=Y^\ell+R(Y),\qquad \deg R<kp.
$$

This is an identity of formal polynomials. Each shift $i$ denotes its image in the prime subfield. The zero polynomial has degree $-\infty$, so when $k=0$ the remainder must be zero.

## Depends on

- [Prime number](../../../../NumberTheory/primes-primality/prime-number.md)
- [The Galois field with pⁿ elements](../../../../FieldTheory/finite-fields/finite-field-existence.md)
- [Every field has a smallest subfield, a copy of the rationals or of a prime field](../../../../FieldTheory/extensions-and-closure/algebraic-extensions-and-degree/smallest-subfield-of-a-field.md)
- [Polynomials in one variable over a semiring](../../univariate-polynomial-arithmetic/polynomial-ring.md)
- [Sum over a finite set](../../../big-operators/sums-and-products-over-finite-sets/sum.md)

## Proof depends on

- [Invertibility of the translate coefficient matrix](translate-coefficient-matrix.md), with rows indexed by the shifts and columns by the degree offsets $j$.
- In the binomial expansion of $(Y+i)^N$ with $N=kp+p-1$, the coefficient of $Y^{N-j}$ is $\binom{N}{j}i^j$ for $0\le j\le N$.
- Right multiplication of row vectors by an invertible matrix is surjective. A polynomial has degree less than $kp$ exactly when all coefficients in degrees at least $kp$ vanish.

## Sources

- Stefan Maubach and Roel Willems, [*Polynomial automorphisms over finite fields: Mimicking tame maps by the Derksen group*](https://www.math.bas.bg/serdica/2011/2011-305-322.pdf), *Serdica Mathematical Journal* 37 (2011), no. 4, 305–322, Lemma 2.4 and its proof, p. 309.
- Mathlib, [`Polynomial.coeff_X_add_C_pow`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Polynomial/Coeff.lean#L277-L286 "Polynomial.coeff_X_add_C_pow") and [`Nat.choose_symm`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Data/Nat/Choose/Basic.lean#L196-L198 "Nat.choose_symm") for the coefficients, [`Matrix.vecMul_surjective_iff_isUnit`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/Matrix/NonsingularInverse.lean#L343-L345 "Matrix.vecMul_surjective_iff_isUnit") for the row-vector equation and [`Polynomial.degree_lt_iff_coeff_zero`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Polynomial/Degree/Defs.lean#L495-L498 "Polynomial.degree_lt_iff_coeff_zero") for the remainder.
