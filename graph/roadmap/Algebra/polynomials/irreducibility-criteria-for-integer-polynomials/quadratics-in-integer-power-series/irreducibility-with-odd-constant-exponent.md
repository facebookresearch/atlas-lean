# Quadratic irreducibility in the odd-exponent case

**Theorem (Birmajer–Gil–Weiner, Propositions 3.1(ii) and 4.1(ii)).** Let $p$ be a prime, let $m,n\ge 1$ be integers with $n$ odd and $2m>n$, and let $\alpha,\beta\in\mathbb Z$ satisfy $p\nmid\alpha$ and $p\nmid\beta$. Then

$$f(X)=p^n+p^m\beta X+\alpha X^2$$

is irreducible both in $\mathbb Z[[X]]$ and in $\mathbb Z_p[X]$, where $\mathbb Z_p$ denotes the ring of $p$-adic integers.

In the series argument, a proposed factorization into nonunits has normalized constant terms $p^s$ and $p^t$ with $1\le s<t$ and $s+t=n$. The coefficient of $X^2$ forces both linear coefficients to be prime to $p$; the coefficient of $X$ then forces $m=s$, contrary to $2m>n$. For the $2$-adic polynomial, Proposition 4.1(ii) checks the discriminant separately for $n=2m-1$ and $n\le 2m-3$.

## Depends on

- [The ring of p-adic integers](../../../../NumberTheory/p-adic-numbers/p-adic-integers-perfections-and-tilts/p-adic-integers.md)
- [Irreducible elements in a monoid](../../../divisibility-and-gcd/irreducible-elements.md)

## Proof depends on

- [Squares among the units of $\mathbb{Z}_2$](../../../../NumberTheory/p-adic-numbers/local-fields-units-and-extensions/hilbert-symbol/two-formula/is-square-unit-iff-to-zmod-pow-three-eq.md), for the discriminant when $n=2m-1$.

## Sources

- Daniel Birmajer, Juan B. Gil and Michael D. Weiner, [*Factorization of quadratic polynomials in the ring of formal power series over $\mathbb Z$*](https://doi.org/10.1142/S021949880700265X), *Journal of Algebra and Its Applications* **6** (2007), no. 6, 1027–1037. [arXiv:0706.0725v1](https://arxiv.org/pdf/0706.0725v1), Proposition 3.1(ii), pp. 5–6, and Proposition 4.1(ii), p. 11.
