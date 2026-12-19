# The two-variable symbol of the Nuij operator

**Lemma (Kurdyka–Paunescu, Lemma 2.3).** Let $d\ge 1$ be an integer and $a=(a_1,\ldots,a_d)\in\mathbb R^d$. On complex polynomials $p$ in $z$ of degree at most $d$, define

$$
T_a(p)=p+\sum_{k=1}^{d}a_k p^{(k)},
$$

where $p^{(k)}$ is the $k$-th ordinary derivative in $z$. To extend $T_a$ to complex polynomials in $z,w$ of degree at most $d$ in $z$, view each as a polynomial in $w$ and apply $T_a$ to each coefficient, which is a polynomial in $z$. For the monic polynomial

$$
q_a(z)=z^d+\sum_{k=1}^{d}a_k\frac{d!}{(d-k)!}z^{d-k},
$$

this extension satisfies $T_a((z+w)^d)=q_a(z+w)$.

## Depends on

- [Polynomials in one variable over a semiring](../../../polynomials/univariate-polynomial-arithmetic/polynomial-ring.md), for the polynomial rings in which the identity is computed.

## Proof depends on

- [Comparing repeated ordinary differentiation with a Hasse derivative](../../../polynomials/univariate-polynomial-arithmetic/hasse-derivatives-and-taylor-expansion/iterated-ordinary-derivative.md) and [The Hasse derivative of a monomial](../../../polynomials/univariate-polynomial-arithmetic/hasse-derivatives-and-taylor-expansion/monomials.md), for the falling factorial in each differentiated monomial.

## Proof

Set $a_0=1$ and expand $(z+w)^d$ by the binomial theorem. For $0\le j\le d$, the contribution from the derivative of order $j$, before multiplication by $a_j$, is

$$
\sum_{i=j}^{d}\binom{d}{i}\frac{i!}{(i-j)!}z^{i-j}w^{d-i}
=\frac{d!}{(d-j)!}(z+w)^{d-j}.
$$

The equality is the binomial expansion on the right, with the exponent of $z$ indexed by $i-j$. Summing the contributions gives $q_a(z+w)$.

## Sources

- Krzysztof Kurdyka and Laurentiu Paunescu, *Nuij type pencils of hyperbolic polynomials*, Canadian Mathematical Bulletin **60** (2017), no. 3, 561–570. [arXiv:1504.03665v1](https://arxiv.org/abs/1504.03665v1), equation (1.2), p. 2; equation (2.2) and Lemma 2.3, pp. 3–4, including the coefficient comparison in (2.3)–(2.4).
