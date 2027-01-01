# The even coefficient polynomial for Graeffe iteration

Let $X$ and $Y$ be indeterminates over $\mathbb C$, and let $P(X)=\sum_{i=0}^{n}b_iX^i\in\mathbb C[X]$ have degree $n\ge 2$. The **even coefficient polynomial** of $P$ is

$$E_P(Y)=\sum_{j=0}^{\lfloor n/2\rfloor}b_{2j}Y^j\in\mathbb C[Y].$$

The coefficient of $X^{2j}$ in $P$ becomes the coefficient of $Y^j$ in $E_P$. If all the even-position coefficients vanish, then $E_P=0$.

## Depends on

- [Polynomials in one variable over a semiring](../../../polynomials/univariate-polynomial-arithmetic/polynomial-ring.md)

## Remarks

The source cited below is the 2016 arXiv preprint.

## Sources

- R. Becker, M. Sagraloff, V. Sharma and C. Yap, [*A near-optimal subdivision algorithm for complex root isolation based on the Pellet test and Newton iteration*](https://arxiv.org/pdf/1509.06231v4), 2016, §3.2, Definition 2 (p. 14), the formula for $F_e$.
