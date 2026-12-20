# An absolutely convergent complex product can vanish only at a zero factor

Suppose $a_n\in\mathbb C$ and $\prod_{n\ge1}(1+a_n)$ converges absolutely to zero. Then $a_j=-1$ for at least one index $j$.

## Depends on

- [Convergence and absolute convergence of a complex product](convergence-of-complex-partial-products.md): zero is the limit of the complex products, not of the positive comparison products.

## Proof depends on

- [Expansion of a product of affine linear polynomials](../../../Algebra/polynomials/coefficients-of-products-with-linear-factors/prod-c-add-x-mul-c-eq-sum.md): bounded positive partial products bound $\sum_{n=1}^N |a_n|$ by the singleton terms, so $a_n\to0$.
- [The logarithmic series of an absolutely convergent product](logarithmic-representation-in-the-right-half-plane.md): after finitely many terms, $\operatorname{Re} a_n>-1$ and the tail still converges absolutely. It therefore has a nonzero limit. Only the finite initial product can account for the zero limit.

## Sources

- Jiří Lebl, [*Guide to Cultivating Complex Analysis: Working the Complex Field*](https://www.jirka.org/ca/ca.pdf#page=195), v1.10 (November 5, 2026), §8.1, [Proposition 8.1.4 and its proof](https://www.jirka.org/ca/ca.pdf#page=197), p. 197.
