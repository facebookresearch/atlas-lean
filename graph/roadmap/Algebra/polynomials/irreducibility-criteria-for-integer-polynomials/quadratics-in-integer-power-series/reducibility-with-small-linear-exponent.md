# Quadratic reducibility when twice the linear exponent is smaller

**Theorem (Birmajer–Gil–Weiner, Propositions 3.1(i) and 4.1(i)).** Let $p$ be a prime, let $m,n\ge 1$ be integers with $2m<n$, and let $\alpha,\beta\in\mathbb Z$ satisfy $p\nmid\alpha$ and $p\nmid\beta$. Then

$$f(X)=p^n+p^m\beta X+\alpha X^2$$

is a product of two nonunits in $\mathbb Z[[X]]$ and in $\mathbb Z_p[X]$, where $\mathbb Z_p$ denotes the ring of $p$-adic integers. The integer series factors can be chosen with constant terms $p^m$ and $p^{n-m}$.

The series construction in Proposition 3.1(i) starts with a root of $p^{n-2m}Y^2-\beta Y+\alpha$ modulo $p^m$ and then solves successive coefficient equations over $\mathbb Z$. Proposition 4.1(i) uses the same recursion for $p=2$.

## Depends on

- [The ring of p-adic integers](../../../../NumberTheory/p-adic-numbers/p-adic-integers-perfections-and-tilts/p-adic-integers.md)
- [Irreducible elements in a monoid](../../../divisibility-and-gcd/irreducible-elements.md)

## Proof depends on

- [Bézout’s identity for a greatest common divisor](../../../../RingTheory/factorization-domains/euclidean-domains/bezout.md), for the coprime linear equations in the coefficient recursion.
- [Units of $\mathbb{Z}_p$ with square residues are squares, for odd $p$](../../../../NumberTheory/p-adic-numbers/local-fields-units-and-extensions/hilbert-symbol/odd-formula/is-square-of-is-square-to-zmod.md), for the unit part $\beta^2-4\alpha p^{n-2m}$ of the discriminant in Proposition 3.1(i), p. 5.
- [Squares among the units of $\mathbb{Z}_2$](../../../../NumberTheory/p-adic-numbers/local-fields-units-and-extensions/hilbert-symbol/two-formula/is-square-unit-iff-to-zmod-pow-three-eq.md), for the test modulo $8$ on the unit part of the discriminant in Proposition 4.1(i), p. 11.

## Sources

- Daniel Birmajer, Juan B. Gil and Michael D. Weiner, [*Factorization of quadratic polynomials in the ring of formal power series over $\mathbb Z$*](https://doi.org/10.1142/S021949880700265X), *Journal of Algebra and Its Applications* **6** (2007), no. 6, 1027–1037. [arXiv:0706.0725v1](https://arxiv.org/pdf/0706.0725v1), Proposition 3.1(i), pp. 5–6, and Proposition 4.1(i), p. 11.
