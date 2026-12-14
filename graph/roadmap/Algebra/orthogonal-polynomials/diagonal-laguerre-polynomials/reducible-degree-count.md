# Counting reducible diagonal Laguerre degrees

For each real $t\ge 1$, let $E(t)$ be the number of positive integers $m\le t$ for which the diagonal Laguerre polynomial $L_m^{(m)}(X)$ is reducible in $\mathbb Q[X]$. The count is $0$ if there are no such integers.

There exist real constants $C>0$ and $T\ge 2$ such that, for every real $t\ge T$,

$$
E(t)\le C\exp\!\left(\frac{9\log(2t)}{\log\log(2t)}\right).
$$

Here $\log$ is the natural logarithm and $\exp$ is the real exponential function.

## Depends on

- [Generalized Laguerre polynomial and its diagonal specialization](generalized-laguerre-polynomial.md).
- [Polynomials in one variable over a semiring](../../polynomials/univariate-polynomial-arithmetic/polynomial-ring.md), applied to $\mathbb Q[X]$.
- [Irreducible elements in a monoid](../../divisibility-and-gcd/irreducible-elements.md), applied to $\mathbb Q[X]$.
- [Irreducible polynomial](../../../AlgebraicGeometry/elliptic-curves/elliptic-curves-in-projective-coordinates/irreducible-polynomial.md), for irreducibility over $\mathbb Q$.
- [Real logarithm](../../../Analysis/special-functions/elementary-transcendental-functions/real-logarithm/log.md).

## Proof depends on

- Filaseta–Williams, §1, Theorem 2: the counting estimate for degrees admitting a reducible weighted polynomial.
- Filaseta–Williams, §1, paragraph after Theorem 1 (calling Theorem 1 an easy consequence of Theorem 2), together with the §1 opening definition and Theorem 2: taking $a_j=(-1)^j$ gives $|a_0|=|a_m|=1$ and coefficient $(-1)^j\binom{2m}{m-j}/j! = (2m)(2m-1)\cdots(m+j+1)(-1)^j/((m-j)!\,j!)$ of $X^j$ in $L_m^{(m)}(X)$, so every reducible $L_m^{(m)}$ places $m$ in Theorem 2's exceptional set.
- [Newton polygon](../../polynomials/newton-polygon/newton-polygon.md), used in the source's proof of Theorem 2.
- The Newton-polygon and prime-distribution results cited as [3], [4], [5], and [6] in the source's proof of Theorem 2.

## Expansion

Identify and state the Newton-polygon and prime-distribution results cited as [3], [4], [5], and [6] in the proof of Filaseta–Williams, Theorem 2, and supply their proof dependencies. Place the weighted-polynomial counting estimate of Theorem 2 on a page with those dependencies, and supply its specialization to the diagonal Laguerre coefficients.

## Sources

- Michael Filaseta and Richard L. Williams, Jr., [*On the irreducibility of a certain class of Laguerre polynomials*](https://doi.org/10.1016/S0022-314X(02)00129-4), *Journal of Number Theory* **100** (2003), 229–250. Statement locator: §1, Theorem 1. Proof-dependency locators: §1, paragraph after Theorem 1 and Theorem 2. In the [20 September 2002 author manuscript](https://people.math.sc.edu/filaseta/papers/Laguerre0902.pdf), Theorem 1 and the paragraph following it are on manuscript p. 1; Theorem 2 is on manuscript pp. 1–2.
