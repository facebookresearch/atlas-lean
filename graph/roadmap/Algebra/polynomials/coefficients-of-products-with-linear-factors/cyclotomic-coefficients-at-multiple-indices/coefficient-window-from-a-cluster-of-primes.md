# A cyclotomic coefficient window from a cluster of primes

Let $m>1$ be a squarefree integer and $t\ge1$ an integer. For sufficiently large $y$, choose $t$ primes $y<p_1<\cdots<p_t<15y/8$, each congruent to $1$ modulo $m$. Take a prime $q>2p_1$. Put $P=p_1\cdots p_t$ and let $M$ be the one of $P,Pq$ with $\mu(M)=-1$, where $\mu$ is the Möbius function.

For every integer $k$ with $p_t\le k<2p_1$, the ordinary coefficient at index $mM$ is given by the reciprocal coefficients at index $m$:

$$
a(mM,k)=c(m,k)-\mu(m)t\,c(m,k-1).
$$

## Depends on

- [Ordinary and reciprocal cyclotomic coefficient sets](ordinary-and-reciprocal-coefficient-sets.md)
- [Möbius function](../../../../NumberTheory/arithmetic-functions/multiplicative-functions/mobius-and-von-mangoldt-functions/m-bius-inversion-for-arithmetic-functions/mobius-function.md)
- [Prime number](../../../../NumberTheory/primes-primality/prime-number.md)

## Proof depends on

- [Reciprocal cyclotomic coefficients are periodic](periodicity-of-the-reciprocal-coefficients.md)
- The Möbius product for $\Phi_N$ with factors $1-X^d$ for $N>1$.
- Multiplication of formal series modulo a power of $X$.

## Expansion

Reduce the divisor product modulo $X^{2p_1}$. Separate the divisors of $m$ from the single primes $p_j$. Use the parity of the number of prime factors of $M$ to determine the exponent on $\Phi_m$. Extract degree $k$ and use the common residue class of the $p_j$ to combine the shifted coefficients.

## Sources

- Chun-Gang Ji, Wei-Ping Li and Pieter Moree, [*Values of coefficients of cyclotomic polynomials II*](https://arxiv.org/pdf/0711.4898v1), arXiv:0711.4898v1, §3, construction of the auxiliary index and (3)–(4), p. 3. The [arXiv record](https://arxiv.org/abs/0711.4898v1) gives the journal reference *Discrete Math.* **309** (2009), 1720–1723.
- Mathlib: [Polynomial.cyclotomic_eq_prod_X_pow_sub_one_pow_moebius](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Polynomial/Cyclotomic/Basic.lean#L421 "Polynomial.cyclotomic_eq_prod_X_pow_sub_one_pow_moebius") gives the divisor product with factors $X^d-1$ in a fraction field. The sign change for $N>1$ is in §2, p. 2 of the paper.
