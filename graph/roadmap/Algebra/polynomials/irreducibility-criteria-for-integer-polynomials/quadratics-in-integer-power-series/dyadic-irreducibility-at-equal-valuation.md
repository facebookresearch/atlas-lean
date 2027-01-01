# Dyadic quadratic irreducibility when the constant exponent is twice the linear exponent

**Theorem (Birmajer–Gil–Weiner, Proposition 4.2).** Let $m\ge 1$ be an integer and let $\alpha,\beta$ be odd integers. Then

$$f(X)=2^{2m}+2^m\beta X+\alpha X^2$$

is irreducible both in $\mathbb Z[[X]]$ and in $\mathbb Z_2[X]$, where $\mathbb Z_2$ denotes the ring of $2$-adic integers.

For the series ring, the two factors in a proposed nonunit factorization have normalized constant terms $2^m$. If $a_1$ is the first factor's linear coefficient, the coefficient of $X$ forces the other linear coefficient to be $\beta-a_1$. Their product is even, contradicting the odd coefficient of $X^2$. For the polynomial ring, the discriminant is $2^{2m}(\beta^2-4\alpha)$, whose odd part is not $1$ modulo $8$.

## Depends on

- [The ring of p-adic integers](../../../../NumberTheory/p-adic-numbers/p-adic-integers-perfections-and-tilts/p-adic-integers.md)
- [Irreducible elements in a monoid](../../../divisibility-and-gcd/irreducible-elements.md)

## Proof depends on

- [Squares among the units of $\mathbb{Z}_2$](../../../../NumberTheory/p-adic-numbers/local-fields-units-and-extensions/hilbert-symbol/two-formula/is-square-unit-iff-to-zmod-pow-three-eq.md), for testing the odd part of the discriminant modulo $8$.

## Sources

- Daniel Birmajer, Juan B. Gil and Michael D. Weiner, [*Factorization of quadratic polynomials in the ring of formal power series over $\mathbb Z$*](https://doi.org/10.1142/S021949880700265X), *Journal of Algebra and Its Applications* **6** (2007), no. 6, 1027–1037. [arXiv:0706.0725v1](https://arxiv.org/pdf/0706.0725v1), Proposition 4.2, p. 11.
