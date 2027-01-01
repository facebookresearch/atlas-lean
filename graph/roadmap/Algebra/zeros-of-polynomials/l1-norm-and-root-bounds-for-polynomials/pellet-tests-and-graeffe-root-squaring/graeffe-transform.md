# The Graeffe transform from even and odd coefficients

Let $X$ and $Y$ be indeterminates over $\mathbb C$. Let $P(X)=\sum_{i=0}^{n}b_iX^i\in\mathbb C[X]$ have degree $n\ge 2$, so $b_n\ne 0$. Write $E_P(Y)$ and $O_P(Y)$ for the even and odd coefficient polynomials of $P$, respectively. The **Graeffe transform** of $P$, also called its first Graeffe iterate, is

$$G(P)(Y)=(-1)^n\bigl(E_P(Y)^2-YO_P(Y)^2\bigr).$$

If $n$ is even, $E_P(Y)^2$ has degree $n$ and $YO_P(Y)^2$ has no term of degree $n$ or higher. If $n$ is odd, $YO_P(Y)^2$ has degree $n$ and $E_P(Y)^2$ has no term of degree $n$ or higher. Thus $G(P)$ has degree $n$ in either case, even if one of the two coefficient polynomials is zero.

Define the iterates by $P^{[0]}=P$ and $P^{[j+1]}=G(P^{[j]})$ for every integer $j\ge 0$, renaming the indeterminate between steps as needed. Each step forms the even and odd coefficient polynomials from $P^{[j]}$, not from $P$; the degree used in the sign remains $n$.

## Depends on

- [Polynomials in one variable over a semiring](../../../polynomials/univariate-polynomial-arithmetic/polynomial-ring.md)
- [The even coefficient polynomial for Graeffe iteration](graeffe-even-coefficient-polynomial.md)
- [The odd coefficient polynomial for Graeffe iteration](graeffe-odd-coefficient-polynomial.md)

## Remarks

Before applying the transform, the two coefficient polynomials [reconstruct the input by substitution at $X^2$](graeffe-parity-reconstruction.md).

For a disk of center $m\in\mathbb C$ and real radius $r>0$, Algorithm 2 starts with $P(X)=F(m+rX)$, where $F\in\mathbb C[X]$ has degree $n$. The bound $1/4<|a_n|\le 1$ in equation (1) concerns the leading coefficient $a_n$ of $F$; it is not a normalization of the shifted polynomial or of each iterate.

The source cited below is the 2016 arXiv preprint.

## Sources

- R. Becker, M. Sagraloff, V. Sharma and C. Yap, [*A near-optimal subdivision algorithm for complex root isolation based on the Pellet test and Newton iteration*](https://arxiv.org/pdf/1509.06231v4), 2016, §3.2, Definition 2 and Algorithm 1 (p. 14); equation (1) (p. 4), §2 (p. 11), and Algorithm 2 (p. 15) for the disk input and normalization.
