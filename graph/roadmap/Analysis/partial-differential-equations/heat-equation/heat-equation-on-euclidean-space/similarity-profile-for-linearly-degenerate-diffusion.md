# A self-similar heat profile for linearly vanishing diffusivity

Consider the half-line equation $u_t=(xu_x)_x$ for $x,t>0$, with prescribed trace $\lim_{x\downarrow0}u(x,t)=1/t$ at every positive time. Its smooth self-similar solution, with the scaling $u(x,t)=h\,u(hx,ht)$ for $h>0$, is

$$u(x,t)=\frac{1}{t}\exp\!\left(-\frac{x}{t}\right).$$

Uniqueness here is within that similarity class. The coordinate $r=2\sqrt{x}$ turns the spatial operator into the radial planar Laplacian: if $V(r,t)=u(r^2/4,t)$, then $V_{rr}+r^{-1}V_r=(xu_x)_x$ for $r>0$. Thus in the radial coordinate the same profile is a Gaussian in $r$.

## Depends on

- [Classical time derivative](../../../function-spaces/sobolev-classes-on-space-time-cylinders/time-deriv.md): time differentiation is at fixed spatial coordinate; the coefficient multiplying the spatial derivative vanishes at the endpoint.
- [Fundamental solution of the heat equation](../heat-kernel.md): the unit-diffusivity heat kernel in two Euclidean dimensions is $(4\pi t)^{-1}e^{-r^2/(4t)}$. The prescribed trace here gives $4\pi$ times that kernel, not the mass-one planar normalization.

## Proof depends on

- [Chain rule for derivatives of functions of one variable over normed fields](../../../calculus-in-normed-spaces/frechet-derivatives/chain-rule-holomorphic.md): the real chain rule gives $V_r=(r/2)u_x$ and $V_{rr}=u_x/2+(r^2/4)u_{xx}$, proving the radial identity. Equivalently, scaling space and time by the same factor preserves the half-line equation, and the amplitude factor $h$ preserves the boundary value $1/t$. Taking $h=1/t$ in the similarity rule gives $u=t^{-1}F(s)$ for $s=x/t$, with $F(0+)=1$.
- [Product rule for partial derivatives](../../../../Probability/stochastic-calculus/fokker-planck-equation/pderiv-mul.md): substitution gives $u_t=-t^{-2}(F+sF^\prime)$ and $(xu_x)_x=t^{-2}(sF^\prime)^\prime$. The equation therefore gives $[s(F^\prime+F)]^\prime=0$ for $s>0$, or $s(F^\prime+F)=C$.
- [Integral of a derivative on an ordered interval](../../../real-functions/integration/integral-of-a-derivative-on-an-ordered-interval.md): integrate $(e^sF(s))^\prime=C e^s/s$ from $s$ to $1$. If $C\ne0$ the integral diverges in magnitude as $s\downarrow0$, since $e^v/v\ge1/v$ on $(0,1]$. This contradicts the finite trace. Hence $C=0$, and $F(0+)=1$ fixes $F(s)=e^{-s}$. Conversely this profile satisfies the differential equation for $F$, has the required trace, and is smooth for positive time.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=135), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026). Finding the self-similar solution is posed as an exercise in Chapter 3, Problem 13, printed p. 125. For the planar heat kernel used to identify the radial profile see §3.2.4, (3.2.18) and (3.2.24), p. 111.
