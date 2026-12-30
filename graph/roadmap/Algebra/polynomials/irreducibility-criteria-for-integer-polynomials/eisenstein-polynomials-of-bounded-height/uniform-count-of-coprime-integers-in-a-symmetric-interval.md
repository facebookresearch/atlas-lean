# Uniform count of coprime integers in a symmetric interval

For positive integers $s$ and $H$, let $\varphi(s,H)$ count the integers $a$ in the closed
interval $[-H,H]$ with $\gcd(|a|,s)=1$. Write $\varphi(s)$ for Euler’s totient and $\omega(s)$
for the number of distinct prime divisors of $s$. Then

$$
\varphi(s,H)=\frac{2H\varphi(s)}{s}+O\!\left(2^{\omega(s)}\right).
$$

The implied constant is absolute, uniform in both $s$ and $H$, including when $s>H$.
Zero is counted exactly when $s=1$, in which case $\omega(1)=0$ and $\varphi(1,H)=2H+1$.

## Depends on

- [Euler’s totient function](../../../../NumberTheory/arithmetic-functions/divisor-totient-functions/euler-s-totient-function/euler-totient.md)

## Proof depends on

- [Möbius count of coprime elements in a finite set](../../../../NumberTheory/arithmetic-functions/multiplicative-functions/mobius-and-von-mangoldt-functions/moebius-coprime-count/card-filter-coprime-eq-sum-moebius-multi.md)
- [Positive multiples up to a bound](positive-multiples-up-to-a-bound.md)
- [Möbius sum for Jordan’s totient](../../../../NumberTheory/arithmetic-functions/divisor-totient-functions/totient-functions/jordan-s-totient-function/jordan-totient-eq-sum-moebius.md)
- [Jordan’s totient of order one is Euler’s totient](../../../../NumberTheory/arithmetic-functions/divisor-totient-functions/totient-functions/jordan-s-totient-function/jordan-totient-one-apply.md)
- [Möbius function](../../../../NumberTheory/arithmetic-functions/multiplicative-functions/mobius-and-von-mangoldt-functions/m-bius-inversion-for-arithmetic-functions/mobius-function.md)
- [Squarefree divisors as products of distinct primes](squarefree-divisors-as-products-of-distinct-primes.md)

## Sources

- [Sources for the coprime count](README.md#sources-for-the-coprime-count)
