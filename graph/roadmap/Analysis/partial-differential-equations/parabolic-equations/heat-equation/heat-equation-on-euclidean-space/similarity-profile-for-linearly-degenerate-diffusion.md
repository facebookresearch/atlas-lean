# A self-similar heat profile for linearly vanishing diffusivity

Consider the half-line equation $u_t=(xu_x)_x$ for $x,t>0$, with prescribed trace $\lim_{x\downarrow0}u(x,t)=1/t$ at every positive time. Its smooth self-similar solution, with the scaling $u(x,t)=h\,u(hx,ht)$ for $h>0$, is

$$u(x,t)=\frac{1}{t}\exp\!\left(-\frac{x}{t}\right).$$

Uniqueness here is within that similarity class. The coordinate $r=2\sqrt{x}$ turns the spatial operator into the radial planar Laplacian: if $V(r,t)=u(r^2/4,t)$, then $V_{rr}+r^{-1}V_r=(xu_x)_x$ for $r>0$. Thus in the radial coordinate the same profile is a Gaussian in $r$.

## Depends on

- [Classical time derivative](../../../../function-spaces/sobolev-classes-on-space-time-cylinders/time-deriv.md): time differentiation is at fixed spatial coordinate; the coefficient multiplying the spatial derivative vanishes at the endpoint.
- [Fundamental solution of the heat equation](../heat-kernel.md): the unit-diffusivity heat kernel in two Euclidean dimensions is $(4\pi t)^{-1}e^{-r^2/(4t)}$. The prescribed trace here gives $4\pi$ times that kernel, not the mass-one planar normalization.

## Proof depends on

- [Chain rule for derivatives of functions of one variable over normed fields](../../../../calculus-in-normed-spaces/frechet-derivatives/chain-rule-holomorphic.md): the one-variable chain rule.
- [Product rule for partial derivatives](../../../../../Probability/stochastic-calculus/fokker-planck-equation/pderiv-mul.md): the product rule.
- [Integral of a derivative on an ordered interval](../../../../real-functions/integration/integral-of-a-derivative-on-an-ordered-interval.md): integrating a derivative over an interval.

## Expansion

A good expansion links:

- a page for the half-line equation $u_t=(xu_x)_x$ with diffusivity $x$;
- the reduction of a solution with $u(x,t)=h\,u(hx,ht)$ for all $h>0$ to a profile, $u(x,t)=t^{-1}F(x/t)$;
- the Laplacian of a radial function on the plane, $V_{rr}+r^{-1}V_r$ for $r>0$;
- the divergence of $\int_s^1 e^v v^{-1}\,dv$ as $s\downarrow0$.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=135), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026). Chapter 3, Problem 13, printed p. 125, for the equation, the boundary trace and the self-similar setting, which the book poses as an exercise; §3.2.4, (3.2.18) and (3.2.24), p. 111, for the planar heat kernel. The main result is derived here.
