# Finite-mass similarity profiles for forward and backward quadratic diffusion

Consider the mass-preserving scaling $u(x,t)=t^{-1/3}F(xt^{-1/3})$ on the line for $t>0$. The sign of the diffusion term changes the possible nonnegative profiles:

- For $u_t=(u u_x)_x$, each $R>0$ gives a weak solution with $F(\xi)=(R^2-\xi^2)_+/6$, where $a_+=\max(a,0)$. Its mass is $2R^3/9$ at every time, and its support is $[-Rt^{1/3},Rt^{1/3}]$. It is not a classical solution at the moving endpoints.
- For $u_t=-(u u_x)_x$, the only nonnegative $C^2$ profile with $\int_{\mathbb R} F(\xi)\,d\xi<\infty$ is $F=0$. No symmetry or prescribed flux at infinity is assumed.

Here the forward weak equation means $\iint (u\varphi_t-u u_x\varphi_x)\,dx\,dt=0$ for every smooth test function compactly supported in $\mathbb R\times(0,\infty)$.

## Depends on

- [The space $L^p$ of a measure](../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md): finite mass for a nonnegative profile is integrability with respect to Lebesgue measure on the line.
- [Test function on an open set](../../weak-solutions-of-elliptic-equations/is-test-function-on.md): the weak equation is tested only away from the initial time; no initial measure is required.

## Proof depends on

- [Chain rule for derivatives of functions of one variable over normed fields](../../../calculus-in-normed-spaces/frechet-derivatives/chain-rule-holomorphic.md): for a trial form $t^{-a}F(xt^{-b})$ the mass scales as $t^{b-a}$ and matching powers in the equation gives $a+1=2a+2b$. Thus a fixed positive mass selects $a=b=1/3$. With this scaling the time derivative is $-t^{-4/3}(\xi F)^{\prime}/3$ and the forward diffusion is $t^{-4/3}(FF^{\prime})^{\prime}$. On $|\xi|<R$, the stated quadratic satisfies $FF^{\prime}=-\xi F/3$; outside, both sides vanish.
- [Weak time derivative on the cylinder](../../../function-spaces/sobolev-classes-on-space-time-cylinders/is-weak-time-deriv-on.md): integrate by parts on the interior and exterior of the two moving endpoints. The time-boundary terms there vanish because the profile reaches zero continuously, and the spatial-boundary terms vanish because $u u_x$ also tends to zero there. This gives the weak identity, although the one-sided spatial derivatives of $u$ differ. Substitution in the mass integral leaves $2\int_0^R(R^2-\xi^2)\,d\xi/6=2R^3/9$.
- [Integral of a derivative on an ordered interval](../../../real-functions/integration/integral-of-a-derivative-on-an-ordered-interval.md): for the backward sign the profile equation integrates to $FF^{\prime}-\xi F/3=C$ globally. If $F$ never vanishes it is positive: when $C\ge0$, $F^{\prime}\ge\xi/3$ on the positive ray, forcing at least quadratic growth; when $C<0$, $F^{\prime}\le\xi/3$ on the negative ray, giving the same lower bound at the other end after integration towards zero. Both violate integrability. If $F$ has a zero then $C=0$, so on each connected positive component $F=\xi^2/6+B$. Such a strictly convex quadratic cannot be positive between two finite zero endpoints, and on an unbounded component its integral diverges. Thus no positive component remains.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=134), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026). Finding a finite-mass similarity solution for forward nonlinear diffusion is posed as an exercise in Chapter 3, Problem 11, printed p. 124; here the exponent is specialized to $m=1$. The reversed sign with a nonnegative finite-mass smooth solution is posed as an exercise in Problem 15, p. 125. The displayed forward weak solution and the nonexistence argument for a nonzero backward profile are deductions in the specified mass-preserving similarity class.
