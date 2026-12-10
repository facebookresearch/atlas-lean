# Transfer function of a scalar constant-coefficient ODE

Consider an equation $a_n y^{(n)}+\cdots+a_1 y'+a_0 y=g$ on $t\geq 0$, of order $n\geq 1$ with constant coefficients and $a_n\ne 0$. Take zero initial data: $y^{(j)}(0)=0$ for $0\leq j<n$, with $y^{(0)}=y$. Write $G$ and $Y$ for the one-sided Laplace transforms of the input $g$ and the output $y$.

If the transformed equation is $P(s)Y(s)=G(s)$, the **transfer function** is the multiplier $H(s)=1/P(s)$ relating $Y(s)$ to $G(s)$ by $Y(s)=H(s)G(s)$. Here $s$ is in the common domain of the transforms and $P(s)\ne 0$.

## Depends on

- [Fréchet derivative at a point](../../../calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md)
- [The one-sided Laplace transform](../../../harmonic-analysis/integral-transforms/laplace-transform/laplace.md)

## Sources

- Jiří Lebl, [*Notes on Diffy Qs: Differential Equations for Engineers*](https://www.jirka.org/diffyqs/diffyqs.pdf), 6th ed., version 6.11 (May 18, 2026), §0.3, equation (2), p. 18 (scalar linear equation); §6.2.4, p. 304 (definition preceding Example 6.2.3).
