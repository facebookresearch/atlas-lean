# Neumann tent data on a modified Helmholtz strip

On $0<x<1$, $y\in\mathbb R$, solve $u_{xx}+u_{yy}-4u=0$ with $u_x(0,y)=0$ and $u_x(1,y)=\max(1-|y|,0)$. Among bounded real functions that are $C^2$ inside and $C^1$ up to the edges, the unique solution is

$$u(x,y)=\int_{\mathbb R}\cos(2\pi k y)\,T(k)\,\frac{\cosh(x\lambda(k))}{\lambda(k)\sinh\lambda(k)}\,dk,\qquad \lambda(k)=\sqrt{4+4\pi^2k^2},$$

where $T(k)=(\sin(\pi k)/(\pi k))^2$ for $k\ne0$ and $T(0)=1$. The edge derivatives are taken in the positive $x$ direction on both sides.

## Depends on

- [Nondivergence-form second-order operator](is-nondivergence-form.md)

## Proof depends on

- [Fourier inversion formula](../../../../harmonic-analysis/fourier-transform/fourier-inv-fourier-eq.md)
- [Parameter derivative of an integral under a dominated derivative](../../../../../MeasureTheory/integration/differentiation-under-the-integral-sign/parameter-derivative-of-an-integral-under-a-dominated-derivative.md)
- [Weak maximum principle for nondivergence-form uniformly elliptic operators](weak-maximum-principle-for-nondivergence-elliptic.md)

## Expansion

A good expansion links:

- a page for the Fourier transform of the tent function $\max(1-|y|,0)$, which is $T(k)$;
- a page for the uniqueness of bounded solutions of $u_{xx}+u_{yy}-4u=0$ on the strip with zero Neumann data on both edges, in the class of the statement (a maximum principle with the barrier $(1+(x-\tfrac12)^2)\cosh y$);
- the [Fourier inversion formula](../../../../harmonic-analysis/fourier-transform/fourier-inv-fourier-eq.md), the [Parameter derivative of an integral under a dominated derivative](../../../../../MeasureTheory/integration/differentiation-under-the-integral-sign/parameter-derivative-of-an-integral-under-a-dominated-derivative.md), the [Dominated convergence theorem](../../../../../MeasureTheory/integration/convergence-theorems-and-modes-of-convergence/dominated-convergence-theorem/README.md) and the [Mean value theorem for real functions](../../../../real-functions/differential-calculus/mean-value-and-taylor-theorems/mean-value-theorem.md).

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=218), snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), Problems to Section 5.3, Problem 8, printed p. 208, for the setting: the equation $\Delta u-4u=0$ in the strip $0<x<1$, $y\in\mathbb R$, with $u_x=0$ at $x=0$, $u_x$ equal to $\max(1-|y|,0)$ at $x=1$, and $u$ bounded. The main result is derived here.
