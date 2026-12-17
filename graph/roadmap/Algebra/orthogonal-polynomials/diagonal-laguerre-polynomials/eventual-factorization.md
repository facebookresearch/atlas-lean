# Eventual factorization alternative for diagonal Laguerre polynomials

There exists an integer $M\ge 2$ such that, for every integer $m\ge M$, the diagonal Laguerre polynomial $L_m^{(m)}(X)$ is either irreducible in $\mathbb Q[X]$ or has a factorization

$$
L_m^{(m)}(X)=g(X)h(X)
$$

with $g,h\in\mathbb Q[X]$, $\deg g=1$, $\deg h=m-1$, and $h$ irreducible in $\mathbb Q[X]$.

## Depends on

- [Generalized Laguerre polynomial and its diagonal specialization](generalized-laguerre-polynomial.md).
- [Polynomials in one variable over a semiring](../../polynomials/univariate-polynomial-arithmetic/polynomial-ring.md), applied to $\mathbb Q[X]$.
- [Irreducible elements in a monoid](../../divisibility-and-gcd/irreducible-elements.md), applied to $\mathbb Q[X]$.
- [Irreducible polynomial](../../../AlgebraicGeometry/elliptic-curves/elliptic-curves-in-projective-coordinates/irreducible-polynomial.md), for irreducibility over $\mathbb Q$.

## Proof depends on

- Filaseta–Williams, §1, Theorem 2: the eventual factorization alternative for the weighted polynomials.
- Filaseta–Williams, §1, paragraph after Theorem 1 (calling Theorem 1 an easy consequence of Theorem 2), together with the §1 opening definition and Theorem 2: taking $a_j=(-1)^j$ gives $|a_0|=|a_m|=1$ and coefficient $(-1)^j\binom{2m}{m-j}/j! = (2m)(2m-1)\cdots(m+j+1)(-1)^j/((m-j)!\,j!)$ of $X^j$ in $L_m^{(m)}(X)$, so $L_m^{(m)}$ is one of Theorem 2's weighted polynomials and its eventual linear-times-irreducible alternative applies.
- [Newton polygon](../../polynomials/newton-polygon/newton-polygon.md), used in the source's proof of Theorem 2.
- The Newton-polygon and prime-distribution results cited as [3], [4], [5], and [6] in the source's proof of Theorem 2.
- Filaseta–Williams, §1, paragraph after Theorem 3: the quadratic-factor argument discussed around Lemma 2.

## Expansion

Identify and state the Newton-polygon and prime-distribution results cited as [3], [4], [5], and [6] in the proof of Filaseta–Williams, Theorem 2, and supply their proof dependencies. Place the weighted-polynomial factorization alternative of Theorem 2 on a page with those dependencies, including the quadratic-factor argument discussed around Lemma 2, and supply its specialization to the diagonal Laguerre coefficients.

## Sources

- Michael Filaseta and Richard L. Williams, Jr., [*On the irreducibility of a certain class of Laguerre polynomials*](https://doi.org/10.1016/S0022-314X(02)00129-4), *Journal of Number Theory* **100** (2003), 229–250. Statement locator: §1, Theorem 1; proof-dependency locators: §1, paragraph after Theorem 1, Theorem 2, and paragraph after Theorem 3. In the [20 September 2002 author manuscript](https://people.math.sc.edu/filaseta/papers/Laguerre0902.pdf), Theorem 1 and the paragraph following it are on manuscript p. 1; Theorem 2 is on manuscript pp. 1–2; the paragraph after Theorem 3 is on manuscript p. 2.
