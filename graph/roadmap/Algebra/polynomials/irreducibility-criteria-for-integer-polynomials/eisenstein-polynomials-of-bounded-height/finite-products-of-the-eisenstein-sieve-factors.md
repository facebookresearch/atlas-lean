# Finite products of the Eisenstein sieve factors

Let $d\ge 2$, $k\ge 1$ and $M\ge 1$ be integers. Write $\mu$ for the Möbius
function and $\varphi$ for Euler's totient. Then

$$
\prod_{p\mid M}\left(1-\frac{(p-1)^k}{p^{d+k}}\right)
=\sum_{s\mid M}\frac{\mu(s)\varphi(s)^k}{s^{d+k}}.
$$

The product uses each prime divisor of $M$ once. The sum includes every positive
divisor, even when $M$ has a repeated prime factor. For $M=1$ the product is
empty and the only summand is $1$.

## Depends on

- [Möbius function](../../../../NumberTheory/arithmetic-functions/multiplicative-functions/mobius-and-von-mangoldt-functions/m-bius-inversion-for-arithmetic-functions/mobius-function.md)
- [Euler's totient function](../../../../NumberTheory/arithmetic-functions/divisor-totient-functions/euler-s-totient-function/euler-totient.md)

## Proof depends on

- [Squarefree divisors as products of distinct primes](squarefree-divisors-as-products-of-distinct-primes.md)
- [Möbius function](../../../../NumberTheory/arithmetic-functions/multiplicative-functions/mobius-and-von-mangoldt-functions/m-bius-inversion-for-arithmetic-functions/mobius-function.md)
- [Jordan's totient of order one is Euler's totient](../../../../NumberTheory/arithmetic-functions/divisor-totient-functions/totient-functions/jordan-s-totient-function/jordan-totient-one-apply.md), to identify the order-one Jordan totient with Euler’s totient.
- [Jordan's totient function is multiplicative](../../../../NumberTheory/arithmetic-functions/divisor-totient-functions/totient-functions/jordan-s-totient-function/is-multiplicative-jordan-totient.md), at order one.
- [Jordan's totient at primes](../../../../NumberTheory/arithmetic-functions/divisor-totient-functions/totient-functions/jordan-s-totient-function/jordan-totient-prime.md), at order one, for the totient at a prime.

## Expansion

Index the expansion by subsets of the prime divisors. Identify the sign and the
totient of each subset product and account for the nonsquarefree divisors.

## Sources

Derived by finite expansion from the squarefree divisor description and the
prime values and multiplicativity of the totient.
