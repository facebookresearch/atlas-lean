# The reflected derivative as a linear combination of a polynomial and its derivative

Let $P(z)=\sum_{k=0}^n a_kz^k$ be a complex polynomial of degree $n\ge 1$. Suppose
$|\omega|=1$ and $a_{n-k}=\omega\overline{a_k}$ for every $0\le k\le n$. Define the
reflected derivative by

$$
Q(z)=\sum_{k=1}^n k\,\overline{a_k}\,z^{n-k}.
$$

For $z\ne 0$ one has $Q(z)=z^{n-1}\overline{P'(1/\overline z)}$. The polynomial identity

$$
\omega Q(z)=nP(z)-zP'(z)
$$

holds also at $z=0$, where $Q(0)=n\overline{a_n}\ne 0$.

## Depends on

- [Self-inversive polynomials](self-inversive.md), for the common factor $\omega$.
- [Polynomials in one variable](../../../polynomials/univariate-polynomial-arithmetic/polynomial-ring.md)
- [Coefficients of the formal derivative](../../../polynomials/univariate-polynomial-arithmetic/hasse-derivatives-and-taylor-expansion/coefficients-of-the-formal-derivative/statement.md)

## Proof depends on

- [Coefficients of the formal derivative](../../../polynomials/univariate-polynomial-arithmetic/hasse-derivatives-and-taylor-expansion/coefficients-of-the-formal-derivative/statement.md)
- [Self-inversive polynomials](self-inversive.md), for the coefficient relation.

## Sources

[Conventions for the reflected derivative](README.md#conventions-for-the-reflected-derivative). The identities are derived here.
