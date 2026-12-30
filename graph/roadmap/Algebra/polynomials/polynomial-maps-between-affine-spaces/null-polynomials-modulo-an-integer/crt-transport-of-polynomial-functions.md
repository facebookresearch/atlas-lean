# The Chinese remainder map transports polynomial functions

Let $m,n\geq 2$ be integers with $\gcd(m,n)=1$. For each integer $d\geq 2$, put $R_d=\mathbb Z/d\mathbb Z$ and write $[a]_d$ for the class of an integer $a$ in $R_d$. Let $c:R_{mn}\to R_m\times R_n$ be the Chinese remainder ring isomorphism given by $c([a]_{mn})=([a]_m,[a]_n)$.

For a commutative ring $T$ with identity, write $G(T)$ for the ring of functions $T\to T$ represented by polynomials in $T[X]$, with pointwise addition and multiplication. Conjugation by $c$ gives a ring isomorphism

$$G(R_{mn})\longrightarrow G(R_m\times R_n),\qquad f\longmapsto c\circ f\circ c^{-1}.$$

## Depends on

- [Polynomial functions and null polynomials on a residue ring](polynomial-functions.md)
- [Quotient ring of a commutative ring by an ideal](../../../../RingTheory/commutative-rings/ideals-and-ideal-operations/quotient-ring.md)
- [Chinese remainder theorem as an algebra isomorphism](../../../../RingTheory/ideals-and-constructions/chinese-remainder-theorem-for-polynomial-quotien/quotient-inf-alg-equiv-pi-quotient.md)

## Proof depends on

- [Polynomial functions and null polynomials on a residue ring](polynomial-functions.md)
- [Chinese remainder theorem as an algebra isomorphism](../../../../RingTheory/ideals-and-constructions/chinese-remainder-theorem-for-polynomial-quotien/quotient-inf-alg-equiv-pi-quotient.md)
- [Simultaneous integer congruences for coprime moduli](../../../../NumberTheory/congruences/covering-systems/minimum-modulus-of-covering-systems/exists-lift-mod-eq.md)

## Sources

- E. Specker, N. Hungerbühler and M. Wasem, [*The ring of polyfunctions over ℤ/nℤ*](https://arxiv.org/pdf/2106.11788v2), Comm. Algebra 51 (2023), 116–134; arXiv:2106.11788v2, §1, p. 2, for polynomial representability, and §2.3.1, p. 11, first paragraph, for the coprime residue-ring identification. The displayed map isolates the transport along that identification before splitting into the two factors.
