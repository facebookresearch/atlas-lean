# Natural conditions for two fourth-order actions with tied endpoint traces

Let $u$ be real and $C^4$ on $[0,1]$. Stationary means that the first derivative of the functional at $u$ along each $C^4$ variation preserving the prescribed traces is zero. In the following two cases the interior equation and the two natural boundary conditions, together with the prescribed traces, are necessary and sufficient for stationarity.

**Periodic values and slopes.** For continuous real $f$, consider $\int_0^1((u'')^2+(u')^2+2fu)\,dx-u(1)^2$, subject to $u(0)=u(1)$ and $u'(0)=u'(1)$. The equation and natural conditions are

$$
u^{(4)}-u''+f=0,\qquad u''(1)=u''(0),\qquad u^{\prime\prime\prime}(0)-u^{\prime\prime\prime}(1)=u(1).
$$

**Opposite values and equal slopes.** Consider $\int_0^1((u'')^2-2(u')^2+u^2)\,dx+2u(1)$, subject to $u(0)=-u(1)$ and $u'(0)=u'(1)$. In this case they are

$$
u^{(4)}+2u''+u=0,\qquad u''(1)=u''(0),\qquad u^{\prime\prime\prime}(1)+u^{\prime\prime\prime}(0)+4u'(0)=1.
$$

The sign change in the second prescribed value trace does not apply to the derivative trace.

## Depends on

- [Continuous differentiability on a set](../../../calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md): all endpoint derivatives are one-sided traces on the closed interval.

## Proof depends on

- [Integral of a derivative on an ordered interval](../../../real-functions/integration/integral-of-a-derivative-on-an-ordered-interval.md): integration by parts.
- [Hermite interpolant in Lagrange form](../../../numerical-analysis/quadrature-interpolation-and-differentiation/polynomial-and-spline-interpolation/eval-hermite-interpolant.md): cubic polynomials with prescribed endpoint values and slopes.

## Expansion

A good expansion links:

- A definition page for stationarity of a functional on $C^4[0,1]$ along variations preserving linear endpoint constraints.
- A page for the first variation of a quadratic functional of $u$, $u'$, $u''$: the derivative at $\varepsilon=0$ of $\Phi(u+\varepsilon h)$.
- A page for twofold integration by parts: for $C^4$ functions $u,h$ on $[0,1]$, $\int_0^1u''h''\,dx=[u''h'-u'''h]_0^1+\int_0^1u^{(4)}h\,dx$.
- A page for the fundamental lemma of the calculus of variations: a continuous $g$ on $[0,1]$ with $\int_0^1gh\,dx=0$ for every $C^4$ function $h$ vanishing near both endpoints is zero.
- [Integral of a derivative on an ordered interval](../../../real-functions/integration/integral-of-a-derivative-on-an-ordered-interval.md), for single integrations by parts.
- [Hermite interpolant in Lagrange form](../../../numerical-analysis/quadrature-interpolation-and-differentiation/polynomial-and-spline-interpolation/eval-hermite-interpolant.md), for cubic variations with prescribed endpoint values and slopes.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=339), snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), Problems to Chapter 10, Problems 16 and 17, printed p. 329, for the two functionals and their endpoint constraints, which the book poses as exercises. The main result is derived here.
