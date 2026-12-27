# Two nondecreasing energies for interval wave equations

For $L,c,a>0$ and a real solution $u$ on $0\le x\le L$, write

$$H(t)=\frac12\int_0^L\big(u_t(x,t)^2+c^2u_x(x,t)^2\big)\,dx.$$

Assume $u$ is twice continuously differentiable up to the endpoints on the open time interval under consideration: $u$ and its partial derivatives of order at most two, taken for $0<x<L$, extend continuously to $0\le x\le L$, and values at $x=0$ and $x=L$ mean these extensions. The following two choices give nondecreasing energies for different reasons.

- If $u_{tt}-c^2u_{xx}-a u_t=0$, $u_x(0,t)+b u_t(0,t)=0$ with $b>0$, and $u(L,t)=0$, then $H'(t)=a\int_0^L u_t^2\,dx+bc^2u_t(0,t)^2\ge0$.
- If $u_{tt}-c^2u_{xx}+a u_t=0$, $u(0,t)=0$ and $u_x(L,t)=0$, then $H'(t)=-a\int_0^L u_t^2\,dx$, but $\frac{d}{dt}\big(e^{2at}H(t)\big)=ac^2e^{2at}\int_0^L u_x^2\,dx\ge0$.

## Depends on

- [Continuous differentiability on a set](../../../calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md)

## Proof depends on

- [Symmetry of mixed partial derivatives (Clairaut's theorem)](../../../real-functions/multivariable-calculus/partial-and-directional-derivatives/partial-derivatives-and-symmetry-of-mixed-partia/iterated-partial-deriv-commute.md)
- [Oriented integral balance law](has-deriv-at-integral-of-local-conservat.md)
- [Mean value theorem for real functions](../../../real-functions/differential-calculus/mean-value-and-taylor-theorems/mean-value-theorem.md)

## Expansion

A good expansion links:

- a page for differentiating $t\mapsto\int_\alpha^\beta g(x,t)\,dx$ under the integral sign when $g$ and $\partial_tg$ are continuous on $[\alpha,\beta]\times I$
- a version of the oriented integral balance law for functions that are $C^1$ on an open strip $(0,L)\times I$ with continuous extensions to the closed strip
- a page for the continuity of $t\mapsto\int_\alpha^\beta h(x,t)\,dx$ when $h$ is continuous on $[\alpha,\beta]\times I$

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=102), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026). Problems to §2.7, Problems 7 and 8, printed pp. 92–93, for the setting: the two interval wave problems, their boundary conditions and the energy functionals whose monotonicity is examined. The main result is derived here.
