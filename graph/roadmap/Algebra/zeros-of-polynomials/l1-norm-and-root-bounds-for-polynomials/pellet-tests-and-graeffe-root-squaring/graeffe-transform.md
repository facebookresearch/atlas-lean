# The Graeffe transform from even and odd coefficients

For a complex polynomial $P(X)=\sum_{j=0}^n b_jX^j$ of degree $n\ge2$, collect the even and odd coefficient positions in two polynomials:

$$E(Y)=\sum_{2j\le n} b_{2j}Y^j,\qquad O(Y)=\sum_{2j+1\le n} b_{2j+1}Y^j,$$

where the sums use $j\ge0$. Thus $P(X)=E(X^2)+XO(X^2)$. Its first **Graeffe iterate** is

$$P^{[1]}(Y)=(-1)^n\big(E(Y)^2-YO(Y)^2\big).$$

Write $P^{[0]}=P$ and repeat the same operation on the previous polynomial to form $P^{[j]}$. This operation uses the coefficients of its argument, including when that argument is the disk transform $F(m+rX)$ of the normalized input.

## Depends on

- [Polynomials in one variable over a semiring](../../../polynomials/univariate-polynomial-arithmetic/polynomial-ring.md)

## Proof depends on

None; this is a definition.

## Expansion

Separate the even and odd index ranges when forming the two coefficient polynomials; in each successive step take them from the previous iterate.

## Sources

- R. Becker, M. Sagraloff, V. Sharma and C. Yap, [*A near-optimal subdivision algorithm for complex root isolation based on the Pellet test and Newton iteration*](https://arxiv.org/pdf/1509.06231v4), arXiv:1509.06231v4 (8 November 2016), Definition 2 and Algorithm 1, p. 14. The normalization (1), p. 4, is imposed on the input, not on every iterate.
- R. Becker, M. Sagraloff, V. Sharma and C. Yap, *A near-optimal subdivision algorithm for complex root isolation based on the Pellet test and Newton iteration*, Journal of Symbolic Computation 86 (2018), 51–96 (not read; unverified)
