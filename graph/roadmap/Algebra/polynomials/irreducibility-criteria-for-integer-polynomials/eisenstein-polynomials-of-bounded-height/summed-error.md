# The sieve error sum at and above degree two

Let $H\ge1$ be integral, let $H\to\infty$, and let $\omega(s)$ denote the number of distinct primes dividing $s$. Write $\tau(s)$ for the number of positive divisors. The comparison used is $2^{\omega(s)}\le\tau(s)=s^{o(1)}$ as $s\to\infty$. For fixed integer $d>2$,

$$\sum_{s=2}^{H}\frac{2^{\omega(s)}}{s^{d-1}}=O(1).$$

In the quadratic case the estimate used is

$$\sum_{s=2}^{H}\frac{2^{\omega(s)}}{s}=O\!\left((\log H)^2\right).$$

## Depends on

None; the statement uses only $\omega$ and $\tau$, which it defines.

## Proof depends on

- [Dirichlet's asymptotic for the divisor summatory function](../../../../NumberTheory/arithmetic-functions/divisor-totient-functions/residues-of-rounded-quotients-n-k/divisor-summatory-asymptotic.md), for the divisor summatory estimate used in degree two.
- [Abel summation by parts](../../../../Combinatorics/riordan-arrays-transforms/sequence-transforms/hypersequences/sum-mul-eq-hypersequence-one-mul-add-sum.md)
- [Möbius function](../../../../NumberTheory/arithmetic-functions/multiplicative-functions/mobius-and-von-mangoldt-functions/m-bius-inversion-for-arithmetic-functions/mobius-function.md)
- [Squarefree divisors as products of distinct primes](squarefree-divisors-as-products-of-distinct-primes.md): the comparison of $2^{\omega(s)}$ with $\tau(s)$.
- [A positive natural number is the product of its recorded prime powers](../../../../NumberTheory/primes-primality/divisibility-factorization/reconstruction-from-prime-power-factors/a-positive-natural-number-is-the-product-of-its.md): the growth of $\tau$.
- [Linear lower bound for the exponential](../../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/add-one-le-exp.md): the growth of $\tau$, and the harmonic sum in degree two.
- [Square-root bound for the number of divisors](../../../../NumberTheory/arithmetic-functions/divisor-totient-functions/residues-of-rounded-quotients-n-k/card-divisors-le-two-mul-sqrt.md): the range $d>2$.
- [Reciprocal real powers on the natural numbers](../../../../Analysis/sequences-and-series/convergence/convergence-tests/the-threshold-for-convergence-of-a-p-series/reciprocal-real-powers-on-the-natural-numbers.md): the range $d>2$.
- [Explicit asymptotic for the logarithmic mean of the divisor function](../../../../NumberTheory/exponential-sums/incomplete-exponential-sums/exists-sum-card-divisors-div-sub-le.md): degree two in one step.

## Sources

- R. Heyman and I. E. Shparlinski, [*On the Number of Eisenstein Polynomials of Bounded Height*](https://arxiv.org/pdf/1302.6094v1), Appl. Algebra Engrg. Comm. Comput. 24 (2013), 149–156; locators in arXiv:1302.6094v1, §4, equations (11) and (12), p. 7; the divisor-count comparison is (3), p. 5.
