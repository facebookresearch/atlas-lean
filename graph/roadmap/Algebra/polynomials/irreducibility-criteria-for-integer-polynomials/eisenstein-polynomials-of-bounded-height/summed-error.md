# The sieve error sum at and above degree two

Let $H\ge1$ be integral, let $H\to\infty$, and let $\omega(s)$ denote the number of distinct primes dividing $s$. Write $\tau(s)$ for the number of positive divisors. The comparison used is $2^{\omega(s)}\le\tau(s)=s^{o(1)}$ as $s\to\infty$. For fixed integer $d>2$,

$$\sum_{s=2}^{H}\frac{2^{\omega(s)}}{s^{d-1}}=O(1).$$

In the quadratic case the estimate used is

$$\sum_{s=2}^{H}\frac{2^{\omega(s)}}{s}=O\!\left((\log H)^2\right).$$

## Depends on

- [Möbius function](../../../../NumberTheory/arithmetic-functions/multiplicative-functions/m-bius-inversion-for-arithmetic-functions/mobius-function.md)
- [Dirichlet's asymptotic for the divisor summatory function](../../../../NumberTheory/arithmetic-functions/divisor-totient-functions/part-01/residues-of-rounded-quotients-n-k/divisor-summatory-asymptotic.md), for the divisor summatory estimate used in degree two.

## Proof depends on

- [Dirichlet's asymptotic for the divisor summatory function](../../../../NumberTheory/arithmetic-functions/divisor-totient-functions/part-01/residues-of-rounded-quotients-n-k/divisor-summatory-asymptotic.md), for the divisor summatory estimate used in degree two.
- [Abel summation by parts](../../../../Combinatorics/riordan-arrays-transforms/sequence-transforms/hypersequences/sum-mul-eq-hypersequence-one-mul-add-sum.md)
- [Möbius function](../../../../NumberTheory/arithmetic-functions/multiplicative-functions/m-bius-inversion-for-arithmetic-functions/mobius-function.md)

## Expansion

For the convergent range compare the squarefree-divisor count with the divisor function. For degree two the source uses its summatory estimate and partial summation, not the higher-degree bound.

## Sources

- R. Heyman and I. E. Shparlinski, [*On the Number of Eisenstein Polynomials of Bounded Height*](https://arxiv.org/pdf/1302.6094v1), Appl. Algebra Engrg. Comm. Comput. 24 (2013), 149–156; locators in arXiv:1302.6094v1, §4, equations (11) and (12), p. 7; the divisor-count comparison is (3), p. 5.
