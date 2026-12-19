# Two trace problems for decaying biharmonic modes on the half-plane

Let $f,g$ be Schwartz functions on the real line, with angular Fourier transforms $F(k)=\int_{\mathbb R}e^{-ikx}f(x)\,dx$ and $G$ defined likewise from $g$. Take $s=|k|$. Seek a solution of $\Delta^2 u=0$ for $y>0$, where $\Delta=\partial_x^2+\partial_y^2$, by inverting the modes decaying as $y\to\infty$ for each $k\ne0$:

$$u(x,y)=\frac1{2\pi}\int_{\mathbb R}e^{ikx}(A(k)+yB(k))e^{-sy}\,dk.$$

For the two pairs of traces at $y=0$, the coefficients at $k\ne0$ are:

- $u=f,\ u_y=g$: $A=F$ and $B=G+sF$.
- $u_{yy}=f,\ \partial_y\Delta u=g$: $A=F/s^2+G/s^3$ and $B=G/(2s^2)$.

In the first case $A,B\in L^1(\mathbb R)$ for all the stated data. In the second case they both belong to $L^1$ exactly when $F(0)=F'(0)=0$ and $G(0)=G'(0)=G''(0)=0$. Whenever these integrability conditions hold, the displayed integral gives a classical solution with the specified traces: $u$ is smooth for $y>0$, every partial derivative of $u$ extends continuously to $y\ge0$, and the extended derivatives take the given values at $y=0$. This is a criterion for the two coefficients to be ordinary integrable functions; no assertion is made here about distributional solvability when the criterion fails.

## Depends on

- [The Euclidean plane](r2.md)
- [Fourier transform on the Schwartz space](../../harmonic-analysis/fourier-transform/fourier-transform-clm.md)

## Proof depends on

- [Carathéodory solutions of linear systems with locally integrable inputs](../../ordinary-differential-equations/linear-systems-and-fundamental-matrices/caratheodory-solutions-of-linear-systems-with-locally-integrable-inputs.md)
- [Integral of a derivative on an ordered interval](../../real-functions/integration/integral-of-a-derivative-on-an-ordered-interval.md)
- [Parameter derivative of an integral under a dominated derivative](../../../MeasureTheory/integration/differentiation-under-the-integral-sign/parameter-derivative-of-an-integral-under-a-dominated-derivative.md)
- [Fourier inversion formula](../../harmonic-analysis/fourier-transform/fourier-inv-fourier-eq.md)

## Expansion

A good expansion links:

- a page for the biharmonic operator $\Delta^2$ on functions of $(x,y)$
- the solutions of a linear ordinary differential equation with constant coefficients, as combinations of $y^re^{\lambda y}$ over the roots $\lambda$ of its characteristic polynomial
- Taylor's formula with integral remainder for a smooth function of one real variable

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=216), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), Problems to §5.3, Problem 4(a–b), printed p. 206, for the setting: the biharmonic equation in the upper half-plane with the two pairs of traces at $y=0$, solved by a Fourier transform in $x$. The main result (the coefficient formulas, the integrability criterion and the solution property, in the decaying-mode class chosen here) is derived here.
