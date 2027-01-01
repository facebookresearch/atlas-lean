# The lifting order and the inverse modulo the monic factor

Let $K$ be a field, and let $G,H\in K[[X]][Y]$ such that $H$ is monic in $Y$ of degree $h\ge1$ and $G$ and $H$ have no common factor of positive $Y$-degree in $K((X))[Y]$. Then there is exactly one $U\in K((X))[Y]$ of $Y$-degree less than $h$ such that $H$ divides $UG-1$ in $K((X))[Y]$. For every integer $m\ge0$,

$$
X^m\in(G,H)\subseteq K[[X]][Y]\quad\Longleftrightarrow\quad X^mU\in K[[X]][Y].
$$

So the lifting order $\kappa(G,H)=\min\{k\ge0:X^k\in(G,H)\}$ is finite, and it is $0$ if all coefficients of $U$ lie in $K[[X]]$, and otherwise the largest of the numbers $-\operatorname{ord}_X(c)$ over the nonzero coefficients $c$ of $U$; zero coefficients are left out, which is the same as giving them the order $+\infty$.

## Depends on

- [Polynomials in one variable over a semiring](../../../../Algebra/polynomials/univariate-polynomial-arithmetic/polynomial-ring.md), over $K[[X]]$ and over $K((X))$
- [The fraction field of the power series ring over a field](../../../../RingTheory/formal-power-series/hahn-series/formal-laurent-series-basics/field-of-fractions.md)

## Proof depends on

- [Bézout’s identity for a greatest common divisor](../../../../RingTheory/factorization-domains/euclidean-domains/bezout.md), in $K((X))[Y]$
- [Uniqueness of quotient and remainder for a monic divisor](../../../../Algebra/polynomials/univariate-polynomial-arithmetic/monic-division-uniqueness.md)
- Division with remainder by a monic polynomial over a commutative ring, with a remainder of smaller degree and a unique quotient and remainder (`Polynomial.modByMonic`, `Polynomial.natDegree_modByMonic_lt` and `Polynomial.div_modByMonic_unique` in Mathlib)

## Expansion

Compare the statement with Definition 11 and the first part of the proof of Proposition 8 in the article cited below.

## Sources

- Adrien Poteaux and Martin Weimann, *Computing Puiseux series: a fast divide and conquer algorithm*, *Annales Henri Lebesgue* **4** (2021), 1061–1102, <https://doi.org/10.5802/ahl.97>; in arXiv:1708.09067v2, §4.2, Definition 11 and Proposition 8, p. 18: background, for the lifting order.
- The statement in this form and its proof are derived here.
