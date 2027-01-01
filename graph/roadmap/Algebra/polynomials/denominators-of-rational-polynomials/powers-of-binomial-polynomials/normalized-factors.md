# Normalized complementary factors of a binomial polynomial power

Let $n,m\ge 1$ be integers and work in the ring $\operatorname{Int}(\mathbb Z)$ of
polynomials in $\mathbb Q[x]$ taking integer values at every integer. Put

$$
L_j(x)=\frac{x-n+j}{j}\quad(1\le j\le n),\qquad
B_n(x)=\binom{x}{n}=\prod_{j=1}^n L_j(x).
$$

Then $B_n\in\operatorname{Int}(\mathbb Z)$ and $B_n(n)=1$. For every pair
$F,G\in\operatorname{Int}(\mathbb Z)$ with $FG=B_n^m$, there are unique integers
$0\le u_j\le m$ and a unique sign $\varepsilon\in\{1,-1\}$ such that

$$
F=\varepsilon\prod_{j=1}^n L_j^{u_j},\qquad
G=\varepsilon\prod_{j=1}^n L_j^{m-u_j}.
$$

The identities hold in $\mathbb Q[x]$. They do not require the individual $L_j$ to be
integer-valued. Either complementary factor may be a unit.

## Depends on

- [Integer-valued rational polynomials](../../../../RingTheory/ideals-and-constructions/witt-vectors-delta-rings-and-prisms/witt-vectors/binomial-rings-and-integer-valued-polynomials/integer-valued-polynomials-on-integer-tuples.md), with one variable.
- [Polynomials in one variable](../../univariate-polynomial-arithmetic/polynomial-ring.md)
- [Units in a ring](../../../../GroupTheory/semigroups-and-monoids/ring-unit.md)

## Proof depends on

- [Factorial divisibility of a product of consecutive integers](../prime-power-fixed-divisors-of-integer-polynomial/consecutive-integer-product.md)
- [Unique factorization in a polynomial ring over a unique factorization domain](../../../../RingTheory/factorization-domains/factorization-in-polynomial-rings/polynomial-ring-over-a-ufd-is-a-ufd.md), over $\mathbb Q$.

## Expansion

Separate the root multiplicities in the rational polynomial ring from the two scalar
factors determined by evaluation at $n$.

## Sources

The normalization, including the cases $n=1$ and $m=1$, is derived here. For the
polynomial and the ambient ring, see [Rissner and Windisch](README.md#sources)
(not read; unverified).
