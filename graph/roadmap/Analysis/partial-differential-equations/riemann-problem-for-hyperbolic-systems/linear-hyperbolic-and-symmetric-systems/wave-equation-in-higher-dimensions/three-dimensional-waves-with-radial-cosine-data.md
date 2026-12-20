# Three-dimensional waves with radial cosine data

For the unit-speed wave equation $u_{tt}=\Delta u$ on $\mathbb R^3$, let $r=|x|$ and put $S(r)=\sin(r)/r$ for $r>0$, $S(0)=1$. With initial displacement $\cos r$ and zero velocity, the classical solution at every real time $t$ is

$$u(x,t)=\cos r\cos t-S(r)\,t\sin t.$$

With zero displacement and initial velocity $\cos r$ it is instead

$$u(x,t)=\cos r\sin t+S(r)(t\cos t-\sin t).$$

In particular, the center values are $\cos t-t\sin t$ and $t\cos t$, respectively.

## Depends on

- [Classical wave Cauchy problem in Euclidean space](classical-wave-cauchy-problem.md): the equation is classical also at the spatial origin; the Laplacian differentiates in space only.

## Proof depends on

- [Finite speed of propagation and domain of dependence for the wave equation](../finite-speed-of-propagation-for-wave-equation.md): uniqueness in backward cones.
- [D'Alembert's formula for the wave equation on the line](../../../wave-equation-on-the-line/d-alembert-s-formula.md): the one-dimensional solution formula.
- [Integral of a derivative on an ordered interval](../../../../real-functions/integration/integral-of-a-derivative-on-an-ordered-interval.md): integrating a derivative over an interval.

## Expansion

A good expansion links:

- a page for the Laplacian of a radial function on $\mathbb R^3\setminus\{0\}$, $\Delta U(|x|)=U''(r)+\tfrac2rU'(r)=\tfrac1r(rU)''(r)$ (the identity in the hint to Ivrii's Problem 1, printed p. 293);
- a page showing that $x\mapsto\cos|x|$ and $x\mapsto S(|x|)$ are smooth on $\mathbb R^3$, including at the origin;
- [Finite speed of propagation and domain of dependence for the wave equation](../finite-speed-of-propagation-for-wave-equation.md), for uniqueness of the classical solution at every real time.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=304), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026). Chapter 9, Problem 1(k,l), printed p. 294, for the two Cauchy problems, which the book poses as an exercise (the problem and its radial reduction hint begin on p. 293); §9.2, Theorem 9.2.3, p. 292, for uniqueness in backward cones. The main result is derived here.
