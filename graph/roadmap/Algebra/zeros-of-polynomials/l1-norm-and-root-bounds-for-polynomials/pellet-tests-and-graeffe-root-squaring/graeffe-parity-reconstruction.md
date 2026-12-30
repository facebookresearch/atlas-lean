# Reconstruction from the even and odd coefficient polynomials

Let $X$ and $Y$ be indeterminates over $\mathbb C$, and let $P(X)=\sum_{i=0}^{n}b_iX^i\in\mathbb C[X]$ have degree $n\ge 2$. Let $E_P(Y)$ and $O_P(Y)$ be its even and odd coefficient polynomials. Substituting $Y=X^2$ gives the identity in $\mathbb C[X]$

$$P(X)=E_P(X^2)+XO_P(X^2).$$

The first summand gives $b_{2j}X^{2j}$ for each integer $0\le j\le\lfloor n/2\rfloor$. The second gives $b_{2j+1}X^{2j+1}$ for each integer $0\le j\le\lfloor(n-1)/2\rfloor$. These index ranges partition the terms of $P$ by parity, including when one coefficient polynomial is zero.

## Depends on

- [The even coefficient polynomial for Graeffe iteration](graeffe-even-coefficient-polynomial.md)
- [The odd coefficient polynomial for Graeffe iteration](graeffe-odd-coefficient-polynomial.md)

## Proof depends on

- [Polynomials in one variable over a semiring](../../../polynomials/univariate-polynomial-arithmetic/polynomial-ring.md) — substitution and coefficient comparison.

## Remarks

The source cited below is the 2016 arXiv preprint.

## Sources

- R. Becker, M. Sagraloff, V. Sharma and C. Yap, [*A near-optimal subdivision algorithm for complex root isolation based on the Pellet test and Newton iteration*](https://arxiv.org/pdf/1509.06231v4), 2016, §3.2, Definition 2 (p. 14), the identity $F(x)=F_e(x^2)+xF_o(x^2)$ and its coefficient formulas.
