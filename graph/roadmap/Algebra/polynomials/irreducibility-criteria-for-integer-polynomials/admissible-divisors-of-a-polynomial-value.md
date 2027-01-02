# Admissible divisors of a polynomial value

Let $f\in\mathbb Z[X]$ be nonconstant and let $u\in\mathbb Z$ satisfy $f(u)\ne0$. The set $D_f(u)$ of **admissible divisors** consists of the integers $d$ such that

$$
d\mid f(u)\qquad\text{and}\qquad
\gcd\!\left(d,\frac{f(u)}{d}\right)\mid\gcd(f(u),f'(u)).
$$

Divisors of either sign are allowed. Both gcds are nonnegative and $f'$ is the formal derivative.

## Depends on

- [Polynomials in one variable over a semiring](../univariate-polynomial-arithmetic/polynomial-ring.md) over $\mathbb Z$.
- [The Euclidean algorithm for a pair of elements](../../../RingTheory/factorization-domains/euclidean-domains/euclidean-algorithm.md) over $\mathbb Z$, taking the absolute value of the returned gcd.
- [Hasse differentiation of order $k$](../univariate-polynomial-arithmetic/hasse-derivatives-and-taylor-expansion/definition.md) at $k=1$.

## Sources

- Anca Iuliana Bonciocat, Nicolae Ciprian Bonciocat, Yann Bugeaud, Mihai Cipu and Maurice Mignotte, [*Apollonius circles and the number of irreducible factors of polynomials*](https://www.ssmr.ro/bulletin/pdf/66-2/articol_1.pdf), *Bull. Math. Soc. Sci. Math. Roumanie* **66** (114) (2023), no. 2, 119–138, Definition 1 and (1.1), p. 120.
