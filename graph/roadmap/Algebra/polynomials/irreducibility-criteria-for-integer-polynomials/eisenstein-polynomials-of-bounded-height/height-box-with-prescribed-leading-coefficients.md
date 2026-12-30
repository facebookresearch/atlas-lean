# A height box with prescribed leading coefficients

For integers $d\ge1$ and $H\ge1$ let $I_H=\{-H,-H+1,\ldots,H\}$. Given
$T\subseteq I_H\setminus\{0\}$ define

$$
\mathcal B_d(H;T)=\left\{\sum_{i=0}^d a_iX^i\in\mathbb Z[X]:
a_d\in T,\quad a_i\in I_H\ \text{for }0\le i<d\right\}.
$$

This box requires exact degree $d$ and height $\max_i |a_i|\le H$ but imposes
no divisibility condition. The monic box uses $T=\{1\}$; the box with unrestricted
nonzero leading coefficient uses $T=I_H\setminus\{0\}$.

## Depends on

- [Polynomials in one variable over a semiring](../../univariate-polynomial-arithmetic/polynomial-ring.md)

## Proof depends on

None; this is a definition.

## Expansion

Compare the endpoints with the bounds in §1 of Heyman and Shparlinski. Include
both signs of $H$ among the lower coefficient choices.

## Sources

For the counting conventions see R. Heyman and I. E. Shparlinski, *On the Number of
Eisenstein Polynomials of Bounded Height*, arXiv:1302.6094v1, §1, pp. 1–2.
