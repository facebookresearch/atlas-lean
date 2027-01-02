# An interpolation formula for the inverse modulo a separable factor

Let $L$ be a field, let $G,H\in L[Y]$, and suppose that $H$ is monic of degree $h\ge1$ with $h$ different roots $s_1,\dots,s_h$ in $L$ and that $G(s_i)\ne0$ for all $i$. Let $U\in L[Y]$ have degree less than $h$, with $H$ dividing $UG-1$. Then, with $F=GH$ and $F'$ its derivative in $Y$,

$$
U(Y)=\sum_{i=1}^h\frac{1}{G(s_i)H'(s_i)}\prod_{j\ne i}(Y-s_j)=\sum_{i=1}^h\frac{1}{F'(s_i)}\prod_{j\ne i}(Y-s_j),
$$

and $F'(s_i)=G(s_i)H'(s_i)=G(s_i)\prod_{j\ne i}(s_i-s_j)\ne0$.

## Depends on

- [Polynomials in one variable over a semiring](../../../../Algebra/polynomials/univariate-polynomial-arithmetic/polynomial-ring.md), over $L$

## Proof depends on

- [Lagrange interpolation over a field](../../../../Algebra/polynomials/univariate-polynomial-arithmetic/lagrange-interpolation-over-a-field.md)
- The product rule for the formal derivative of polynomials (`Polynomial.derivative_mul` in Mathlib)

## Related results

- [The lifting order and the inverse modulo the monic factor](lifting-order-and-the-inverse-modulo-the-monic-factor.md), where the polynomial $U$ is the one of that page

## Expansion

Compare the formula with the proof of Proposition 8 in the article cited below.

## Sources

- Adrien Poteaux and Martin Weimann, *Computing Puiseux series: a fast divide and conquer algorithm*, *Annales Henri Lebesgue* **4** (2021), 1061–1102, <https://doi.org/10.5802/ahl.97>; in arXiv:1708.09067v2, §4.2, proof of Proposition 8, p. 18: background, for the interpolation of the cofactor.
- The formula and its proof are derived here.
