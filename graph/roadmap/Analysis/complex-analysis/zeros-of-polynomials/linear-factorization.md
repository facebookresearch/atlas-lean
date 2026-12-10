# Factorization of a complex polynomial into linear factors

For a complex polynomial $p$ of degree $n>0$, there are complex numbers $b,\alpha_1,\ldots,\alpha_k$ and positive integers $m_1,\ldots,m_k$, for some $k\ge 1$, such that

$$
p(z)=b\prod_{j=1}^{k}(z-\alpha_j)^{m_j}
\qquad\text{and}\qquad
\sum_{j=1}^{k}m_j=n.
$$

## Depends on

- [Polynomials in one variable over a semiring](../../../Algebra/polynomials/univariate-polynomial-arithmetic/polynomial-ring.md)

## Proof depends on

- [Nonconstant complex polynomials have a root](../../../Algebra/zeros-of-polynomials/real-rooted-polynomials/roots-ne-zero-of-nat-degree-pos.md)
- [Division algorithm for multivariate polynomials](../../../RingTheory/ideals-and-constructions/gr-bner-bases/division-algorithm.md)

## Expansion

Attach the linear-factor step used in §5.3, p. 86: at a root $a$, division by $z-a$ gives a polynomial of degree one less.

## Sources

- Matthias Beck, Gerald Marchesi, Dennis Pixton and Lucas Sabalka, [*A First Course in Complex Analysis*](https://matthbeck.github.io/papers/complex.pdf), ed. 1.6 (August 2025), §5.3, first paragraph on p. 86 following Theorem 5.3.2; §5.4, Exercise 11, p. 89 (factorization with exponents summing to the degree).
