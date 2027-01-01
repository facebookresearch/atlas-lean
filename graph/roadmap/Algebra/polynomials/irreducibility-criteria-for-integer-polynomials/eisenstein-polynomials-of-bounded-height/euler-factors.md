# Euler products for the two Eisenstein counting constants

Fix an integer $d\ge2$. Write $\mu$ for the Möbius function and $\varphi$ for Euler’s totient. The constants in the monic and unrestricted counts, respectively, have the forms

$$\vartheta_d=-\sum_{s=2}^{\infty}\frac{\mu(s)\varphi(s)}{s^{d+1}}=1-\prod_{p\text{ prime}}\left(1-\frac{p-1}{p^{d+1}}\right),$$

$$\rho_d=-\sum_{s=2}^{\infty}\frac{\mu(s)\varphi(s)^2}{s^{d+2}}=1-\prod_{p\text{ prime}}\left(1-\frac{(p-1)^2}{p^{d+2}}\right).$$

Each product is subtracted from one. The extra totient factor in the second sum corresponds to the restriction on the variable leading coefficient.

## Depends on

- [Möbius function](../../../../NumberTheory/arithmetic-functions/multiplicative-functions/mobius-and-von-mangoldt-functions/m-bius-inversion-for-arithmetic-functions/mobius-function.md)
- [Euler's totient function](../../../../NumberTheory/arithmetic-functions/divisor-totient-functions/euler-s-totient-function/euler-totient.md)

## Proof depends on

- [Finite products of the Eisenstein sieve factors](finite-products-of-the-eisenstein-sieve-factors.md): take $M$ to be the product of a finite set of primes and use $k=1$ for the monic count and $k=2$ for the unrestricted count.
- [A tail bound for the Eisenstein sieve weights](tail-bound-for-the-eisenstein-sieve-weights.md): once the set contains all primes through $H$, the error in either product is at most $H^{1-d}$.
- [Möbius function](../../../../NumberTheory/arithmetic-functions/multiplicative-functions/mobius-and-von-mangoldt-functions/m-bius-inversion-for-arithmetic-functions/mobius-function.md), for $\mu(1)=1$.
- [Euler's totient function](../../../../NumberTheory/arithmetic-functions/divisor-totient-functions/euler-s-totient-function/euler-totient.md), for $\varphi(1)=1$.
- [The count in a monic divisibility class](monic-class-count.md)
- [The count in a divisibility class with variable leading coefficient](general-class-count.md)

## Expansion

Compare the starting indices and signs with Heyman and Shparlinski, equations (9)
and (14). The product includes the empty selection of primes, of weight $1$;
the negated sieve sum starts at $2$.

## Sources

- R. Heyman and I. E. Shparlinski, [*On the Number of Eisenstein Polynomials of Bounded Height*](https://arxiv.org/pdf/1302.6094v1), Appl. Algebra Engrg. Comm. Comput. 24 (2013), 149–156; locators in arXiv:1302.6094v1, §4, equation (9), p. 6, and §5, equation (14), p. 8; absolute convergence noted after (8) and (13), pp. 6–7.
