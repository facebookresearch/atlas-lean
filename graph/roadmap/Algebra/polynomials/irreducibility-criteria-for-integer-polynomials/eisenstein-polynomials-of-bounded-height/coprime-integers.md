# Counting integers coprime to a modulus in a symmetric interval

For integers $s\ge1$ and $H\ge1$, let $\varphi(s,H)$ count the integers $a$ with $|a|\le H$ and $\gcd(a,s)=1$. With $\varphi(s)$ Euler’s totient and $\omega(s)$ the number of distinct prime divisors of $s$ (so $\omega(1)=0$),

$$\varphi(s,H)=\frac{2H\varphi(s)}{s}+O\!\left(2^{\omega(s)}\right).$$

The implied constant is absolute, uniform in $s$ and $H$.

## Depends on

- [Euler's totient function](../../../../NumberTheory/arithmetic-functions/divisor-totient-functions/euler-s-totient-function/euler-totient.md)
- [Möbius function](../../../../NumberTheory/arithmetic-functions/multiplicative-functions/mobius-and-von-mangoldt-functions/m-bius-inversion-for-arithmetic-functions/mobius-function.md)

## Proof depends on

- [Möbius inversion formula for divisor sums](../../../../NumberTheory/arithmetic-functions/multiplicative-functions/mobius-and-von-mangoldt-functions/m-bius-inversion-for-arithmetic-functions/mobius-inversion.md)
- [Möbius function](../../../../NumberTheory/arithmetic-functions/multiplicative-functions/mobius-and-von-mangoldt-functions/m-bius-inversion-for-arithmetic-functions/mobius-function.md)
- [Euler's totient function](../../../../NumberTheory/arithmetic-functions/divisor-totient-functions/euler-s-totient-function/euler-totient.md)
- [Möbius sum for Jordan's totient](../../../../NumberTheory/arithmetic-functions/divisor-totient-functions/totient-functions/jordan-s-totient-function/jordan-totient-eq-sum-moebius.md), for the divisor sum at order one.
- [Jordan's totient of order one is Euler's totient](../../../../NumberTheory/arithmetic-functions/divisor-totient-functions/totient-functions/jordan-s-totient-function/jordan-totient-one-apply.md), to identify the order-one Jordan totient with Euler’s totient.

## Expansion

The inclusion–exclusion count uses the multiples of each positive divisor in the two-sided interval, the divisor-sum identity for the totient, and the number of squarefree divisors.

## Sources

- R. Heyman and I. E. Shparlinski, [*On the Number of Eisenstein Polynomials of Bounded Height*](https://arxiv.org/pdf/1302.6094v1), Appl. Algebra Engrg. Comm. Comput. 24 (2013), 149–156; locators in arXiv:1302.6094v1, §§2–3, notation on p. 3 and Lemma 4 with its proof, p. 4.
