# Radial Robin heat flow from a linear temperature in the unit ball

In the unit ball of $\mathbb R^3$ consider $u_t=\Delta u$, $\partial_r u+u=0$ at $r=1$ and initial temperature $u(x,0)=|x|$, where $r=|x|$. Take the initial trace in $L^2$ of the ball, with classical derivatives through the boundary at positive times. Write $k_n=(n+\tfrac12)\pi$ and $b_n=4(-1)^n/k_n^2-4/k_n^3$ for integers $n\ge0$. The unique solution is radial and, for $t>0$, is given by

$$u(r,t)=\sum_{n=0}^\infty b_n e^{-k_n^2t}\,\frac{\sin(k_n r)}{r}.$$

At $r=0$ the quotient is interpreted as $k_n$. The Robin condition is imposed for positive time, not on the initial datum at the corner $r=1,t=0$.

## Depends on

- [Continuous derivatives up to the boundary](../../../../potential-theory/green-s-identities-and-green-s-functions/differentiability-up-to-the-boundary.md)

## Proof depends on

- [Parameter derivative of an integral under a dominated derivative](../../../../../MeasureTheory/integration/differentiation-under-the-integral-sign/parameter-derivative-of-an-integral-under-a-dominated-derivative.md)
- [The sine Hilbert basis of $L^2([0, 1])$](../../../../ordinary-differential-equations/boundary-value-problems-and-sturm-theory/green-s-operator-of-the-dirichlet-laplacian-on-0/sine-hilbert-basis.md)
- [Integral of a derivative on an ordered interval](../../../../real-functions/integration/integral-of-a-derivative-on-an-ordered-interval.md)
- [Green's first identity](../../../../potential-theory/green-s-identities-and-green-s-functions/first-green-identity.md)

## Expansion

A good expansion links:

- A page stating that $\sin(k|x|)/|x|$, with value $k$ at the origin, is a smooth radial function on $\mathbb R^3$ with $\Delta\psi=-k^2\psi$ (no page yet).
- A page stating that $\sqrt2\sin((n+\tfrac12)\pi\rho)$, $n\ge0$, form an orthonormal basis of $L^2(0,1)$, obtained from [the sine Hilbert basis of $L^2([0, 1])$](../../../../ordinary-differential-equations/boundary-value-problems-and-sturm-theory/green-s-operator-of-the-dirichlet-laplacian-on-0/sine-hilbert-basis.md) (no page yet).
- A page on termwise differentiation of a series whose derivative series converge uniformly by the Weierstrass M-test (no page yet).
- A page on integrating a radial function over a ball of $\mathbb R^3$ in polar coordinates (no page yet).
- A page stating that classical solutions of the heat equation in a ball with the Robin condition $\partial_ru+u=0$ have nonincreasing $L^2$ norm, via [Green's first identity](../../../../potential-theory/green-s-identities-and-green-s-functions/first-green-identity.md), hence are determined by their initial trace (no page yet).

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=290), snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), Problems to Chapter 8, Problem 4(h), printed pp. 279–280, for the setting: the heat equation $u_t=\Delta u$ in the unit ball of $\mathbb R^3$ with the condition $u_r+u=0$ at $r=1$ and initial value $r$. The main result is derived here.
