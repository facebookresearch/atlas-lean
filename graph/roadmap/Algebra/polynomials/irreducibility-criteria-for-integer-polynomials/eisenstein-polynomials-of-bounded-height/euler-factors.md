# Euler products for the two Eisenstein counting constants

Fix an integer $d\ge2$. Write $\mu$ for the Möbius function and $\varphi$ for Euler’s totient. The constants in the monic and unrestricted counts, respectively, have the forms

$$\vartheta_d=-\sum_{s=2}^{\infty}\frac{\mu(s)\varphi(s)}{s^{d+1}}=1-\prod_{p\text{ prime}}\left(1-\frac{p-1}{p^{d+1}}\right),$$

$$\rho_d=-\sum_{s=2}^{\infty}\frac{\mu(s)\varphi(s)^2}{s^{d+2}}=1-\prod_{p\text{ prime}}\left(1-\frac{(p-1)^2}{p^{d+2}}\right).$$

Each product is subtracted from one. The extra totient factor in the second sum corresponds to the restriction on the variable leading coefficient.

## Depends on

- [Möbius function](../../../../NumberTheory/arithmetic-functions/multiplicative-functions/mobius-and-von-mangoldt-functions/m-bius-inversion-for-arithmetic-functions/mobius-function.md)
- [Euler's totient function](../../../../NumberTheory/arithmetic-functions/divisor-totient-functions/euler-s-totient-function/euler-totient.md)

## Proof depends on

- [Möbius function](../../../../NumberTheory/arithmetic-functions/multiplicative-functions/mobius-and-von-mangoldt-functions/m-bius-inversion-for-arithmetic-functions/mobius-function.md)
- [Euler's totient function](../../../../NumberTheory/arithmetic-functions/divisor-totient-functions/euler-s-totient-function/euler-totient.md)
- [The count in a monic divisibility class](monic-class-count.md)
- [The count in a divisibility class with variable leading coefficient](general-class-count.md)
- [Jordan's totient of order one is Euler's totient](../../../../NumberTheory/arithmetic-functions/divisor-totient-functions/totient-functions/jordan-s-totient-function/jordan-totient-one-apply.md), to identify the order-one Jordan totient with Euler’s totient.
- [Jordan's totient function is multiplicative](../../../../NumberTheory/arithmetic-functions/divisor-totient-functions/totient-functions/jordan-s-totient-function/is-multiplicative-jordan-totient.md), at order one.
- [Jordan's totient at primes](../../../../NumberTheory/arithmetic-functions/divisor-totient-functions/totient-functions/jordan-s-totient-function/jordan-totient-prime.md), at order one, for the totient at a prime.

## Expansion

The product step needs absolute convergence, multiplicativity and the values of the Möbius and totient functions on primes and prime powers. Separate the missing index one from the Euler product.

## Sources

- R. Heyman and I. E. Shparlinski, [*On the Number of Eisenstein Polynomials of Bounded Height*](https://arxiv.org/pdf/1302.6094v1), Appl. Algebra Engrg. Comm. Comput. 24 (2013), 149–156; locators in arXiv:1302.6094v1, §4, equation (9), p. 6, and §5, equation (14), p. 8; absolute convergence noted after (8) and (13), pp. 6–7.
