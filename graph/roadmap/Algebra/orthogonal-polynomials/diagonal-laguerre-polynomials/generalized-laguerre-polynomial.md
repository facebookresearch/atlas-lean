# Generalized Laguerre polynomial and its diagonal specialization

Let $m$ be a positive integer, let $\alpha$ be a real number, and let $X$ be an indeterminate. The generalized Laguerre polynomial is

$$
L_m^{(\alpha)}(X)=\sum_{j=0}^{m}
\frac{(m+\alpha)(m-1+\alpha)\cdots(j+1+\alpha)}
{(m-j)!\,j!}(-X)^j.
$$

The summation index $j$ ranges over the integers from $0$ to $m$. The numerator product is empty and equals $1$ when $j=m$. The diagonal specialization is $L_m^{(m)}(X)$, obtained by setting $\alpha=m$.

## Depends on

- [Polynomials in one variable over a semiring](../../polynomials/univariate-polynomial-arithmetic/polynomial-ring.md), applied to $\mathbb R[X]$ and to $\mathbb Q[X]$ for the diagonal specialization.

## Proof depends on

None.

## Sources

- Michael Filaseta and Richard L. Williams, Jr., [*On the irreducibility of a certain class of Laguerre polynomials*](https://doi.org/10.1016/S0022-314X(02)00129-4), *Journal of Number Theory* **100** (2003), 229–250. Definition locator: §1, opening definition; [20 September 2002 author manuscript](https://people.math.sc.edu/filaseta/papers/Laguerre0902.pdf), manuscript p. 1. The source specifies: “where $m$ denotes a positive integer (the degree) and $\alpha$ a real number.”
