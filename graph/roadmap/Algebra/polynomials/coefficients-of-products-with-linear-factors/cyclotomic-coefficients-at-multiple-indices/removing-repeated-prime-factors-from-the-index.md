# Removing repeated primes from the prescribed multiple

Let $p$ be a prime, and let $\ell,d$ be positive integers. For the ordinary and reciprocal cyclotomic coefficient sets,

$$
S(p^\ell d)=S(pd),\qquad R(p^\ell d)=R(pd).
$$

There is no restriction on whether $p$ divides $d$.

## Depends on

- [Ordinary and reciprocal cyclotomic coefficient sets](ordinary-and-reciprocal-coefficient-sets.md)
- [Prime number](../../../../NumberTheory/primes-primality/prime-number.md)

## Proof depends on

- For $p\mid N$, the substitution $\Phi_{pN}(X)=\Phi_N(X^p)$.
- Substituting $X^p$ in polynomials and formal power series preserves products and takes the coefficient of degree $k$ to the coefficient of degree $pk$.

## Sources

- Chun-Gang Ji, Wei-Ping Li and Pieter Moree, [*Values of coefficients of cyclotomic polynomials II*](https://arxiv.org/pdf/0711.4898v1), arXiv:0711.4898v1, Lemma 2 and substitution (2), p. 2. The [arXiv record](https://arxiv.org/abs/0711.4898v1) gives the journal reference *Discrete Math.* **309** (2009), 1720–1723.
- Mathlib: [Polynomial.cyclotomic_expand_eq_cyclotomic](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Polynomial/Cyclotomic/Expand.lean#L88 "Polynomial.cyclotomic_expand_eq_cyclotomic") for the substitution when the prime divides the index.
