# Graeffe iteration after substituting the square of the variable

Let $P\in\mathbb C[X]$ have degree $n\ge 2$, and let $P^{[1]}$ be its first Graeffe iterate. Then the following identity holds in $\mathbb C[X]$:

$$P^{[1]}(X^2)=(-1)^n P(X)P(-X).$$

## Depends on

- [Polynomials in one variable over a semiring](../../../polynomials/univariate-polynomial-arithmetic/polynomial-ring.md)
- [The Graeffe transform from even and odd coefficients](graeffe-transform.md)

## Proof depends on

- [The Graeffe transform from even and odd coefficients](graeffe-transform.md)

## Proof

The even and odd coefficient polynomials $P_e,P_o\in\mathbb C[X]$ satisfy $P(X)=P_e(X^2)+XP_o(X^2)$ and $P(-X)=P_e(X^2)-XP_o(X^2)$. Their product gives

$$P(X)P(-X)=P_e(X^2)^2-X^2P_o(X^2)^2.$$

Multiplying by $(-1)^n$ gives the defining formula for $P^{[1]}$ evaluated at $X^2$.

## Remarks

The cited version is an arXiv preprint. The identity is obtained directly from the defining formula.

## Sources

- R. Becker, M. Sagraloff, V. Sharma and C. Yap, [*A near-optimal subdivision algorithm for complex root isolation based on the Pellet test and Newton iteration*](https://arxiv.org/html/1509.06231v4) (2016), §3.2, Definition 2 (even–odd decomposition and signed Graeffe formula).
