# Finite-mass similarity profiles for forward and backward quadratic diffusion

Consider the mass-preserving scaling $u(x,t)=t^{-1/3}F(xt^{-1/3})$ on the line for $t>0$. The sign of the diffusion term changes the possible nonnegative profiles:

- For $u_t=(u u_x)_x$, each $R>0$ gives a weak solution with $F(\xi)=(R^2-\xi^2)_+/6$, where $a_+=\max(a,0)$. Its mass $\int_{\mathbb R}u(x,t)\,dx$ is $2R^3/9$ at every time, and its support is $[-Rt^{1/3},Rt^{1/3}]$. It is not a classical solution at the moving endpoints.
- For $u_t=-(u u_x)_x$, the only nonnegative $C^2$ profile with $\int_{\mathbb R} F(\xi)\,d\xi<\infty$ is $F=0$. No symmetry or prescribed flux at infinity is assumed.

Here the forward weak equation means $\iint (u\varphi_t-u u_x\varphi_x)\,dx\,dt=0$ for every smooth test function compactly supported in $\mathbb R\times(0,\infty)$.

## Depends on

- [The space $L^p$ of a measure](../../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)
- [Test function on an open set](../../../elliptic-equations/weak-solutions-of-elliptic-equations/is-test-function-on.md)

## Proof depends on

- [Chain rule for derivatives of functions of one variable over normed fields](../../../../calculus-in-normed-spaces/frechet-derivatives/chain-rule-holomorphic.md)
- [Weak time derivative on the cylinder](../../../../function-spaces/sobolev-classes-on-space-time-cylinders/is-weak-time-deriv-on.md)
- [Integral of a derivative on an ordered interval](../../../../real-functions/integration/integral-of-a-derivative-on-an-ordered-interval.md)

## Expansion

A good expansion links:

- the derivatives of the scaling form: $u_t=-\tfrac13t^{-4/3}(\xi F)'(\xi)$ and $(uu_x)_x=t^{-4/3}(FF')'(\xi)$ for $u=t^{-1/3}F(xt^{-1/3})$;
- integration by parts on an interval for a Lipschitz function against a smooth function vanishing at both ends;
- the weak identity for a continuous $u$ that solves the forward equation off the two endpoint curves, with a flux $uu_x$ that extends continuously across them;
- the profile equation $FF'-\tfrac13\xi F=C$ on $\mathbb R$: its only nonnegative $C^1$ solution with finite integral is $F=0$.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=134), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), Chapter 3, Problems 11 and 15, printed pp. 124–125, for the forward and backward quadratic diffusion equations and the question of nonnegative finite-mass similarity solutions; for Problem 11 the exponent is specialized here to $m=1$.

J. L. Vázquez, *The mathematical theories of diffusion: nonlinear and fractional diffusion*, Lecture Notes in Math. 2186 (2017), 205–278, §4.4, (4.6), and §4.5, pp. 25–26 of arXiv:1706.08241v1, gives the compactly supported forward Barenblatt profile and its weak solution interpretation. Here the one-dimensional quadratic-power equation is rescaled in time by a factor of one half. The resulting coefficient $1/6$, mass $2R^3/9$ and the backward nonexistence statement are derived here.
