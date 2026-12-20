# The number of polynomial functions is multiplicative in coprime moduli

For each integer $d\geq 2$, write $R_d=\mathbb Z/d\mathbb Z$ and let $G(R_d)$ be the [ring of polynomial functions](polynomial-functions.md): the functions $R_d\to R_d$ represented by polynomials in $R_d[X]$, with pointwise addition and multiplication. Write $\Psi(d)=|G(R_d)|$ and let $[a]_d$ denote the residue class of an integer $a$ modulo $d$.

For integers $m,n\geq 2$ with $\gcd(m,n)=1$, there is a ring isomorphism

$$G(R_{mn})\simeq G(R_m)\times G(R_n).$$

It sends each $f\in G(R_{mn})$ to the pair $(f_m,f_n)$ determined by the following rule: for any integers $a,b$ with $f([a]_{mn})=[b]_{mn}$, one has $f_m([a]_m)=[b]_m$ and $f_n([a]_n)=[b]_n$. Consequently,

$$\Psi(mn)=\Psi(m)\Psi(n).$$

## Depends on

- [Polynomial functions and null polynomials on a residue ring](polynomial-functions.md)
- [Quotient ring of a commutative ring by an ideal](../../../../RingTheory/commutative-rings/ideals-and-ideal-operations/quotient-ring.md)

## Proof depends on

- [Polynomial functions and null polynomials on a residue ring](polynomial-functions.md)
- [Chinese remainder theorem as an algebra isomorphism](../../../../RingTheory/ideals-and-constructions/chinese-remainder-theorem-for-polynomial-quotien/quotient-inf-alg-equiv-pi-quotient.md)
- [Simultaneous integer congruences for coprime moduli](../../../../NumberTheory/congruences/covering-systems/minimum-modulus-of-covering-systems/exists-lift-mod-eq.md)
- [The Chinese remainder map transports polynomial functions](crt-transport-of-polynomial-functions.md)
- [Polynomial functions on a product ring split by coordinates](product-ring-polynomial-functions.md)

## Sources

- E. Specker, N. Hungerbühler and M. Wasem, [*The ring of polyfunctions over ℤ/nℤ*](https://arxiv.org/pdf/2106.11788v2), Comm. Algebra 51 (2023), 116–134; arXiv:2106.11788v2, §2.3.1, observation before Proposition 11 and Proposition 11(i), p. 11 (proof on p. 12).
