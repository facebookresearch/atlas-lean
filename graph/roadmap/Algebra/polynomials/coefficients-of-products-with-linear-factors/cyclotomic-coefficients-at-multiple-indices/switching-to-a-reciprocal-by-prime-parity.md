# Switching to reciprocal coefficients by prime parity

Let $m>1$ be squarefree and $t\ge1$ an integer. For sufficiently large $y$, choose primes $y<p_1<\cdots<p_t<15y/8$, with $p_j\equiv1\pmod m$ for every $j$. Let $q$ be a prime greater than $2p_1$. Of $P=p_1\cdots p_t$ and $Pq$, denote the product with an odd number of primes by $M$ and the other by $L$.

For every integer $0\le k<2p_1$,

$$
c(mL,k)=a(mM,k).
$$

## Depends on

- [Ordinary and reciprocal cyclotomic coefficient sets](ordinary-and-reciprocal-coefficient-sets.md)
- [Prime number](../../../../NumberTheory/primes-primality/prime-number.md)

## Proof depends on

- [Möbius function](../../../../NumberTheory/arithmetic-functions/multiplicative-functions/mobius-and-von-mangoldt-functions/m-bius-inversion-for-arithmetic-functions/mobius-function.md) for the exponents in the cyclotomic divisor product.
- Inversion of units and multiplication of truncated formal series.

## Sources

- Chun-Gang Ji, Wei-Ping Li and Pieter Moree, [*Values of coefficients of cyclotomic polynomials II*](https://arxiv.org/pdf/0711.4898v1), arXiv:0711.4898v1, §3, the reciprocal construction after Case 2, p. 4, compared with (3), p. 3. The [arXiv record](https://arxiv.org/abs/0711.4898v1) gives the journal reference *Discrete Math.* **309** (2009), 1720–1723.
- Mathlib: [Polynomial.cyclotomic_eq_prod_X_pow_sub_one_pow_moebius](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Polynomial/Cyclotomic/Basic.lean#L421 "Polynomial.cyclotomic_eq_prod_X_pow_sub_one_pow_moebius") for the Möbius product over the divisors of each index.
