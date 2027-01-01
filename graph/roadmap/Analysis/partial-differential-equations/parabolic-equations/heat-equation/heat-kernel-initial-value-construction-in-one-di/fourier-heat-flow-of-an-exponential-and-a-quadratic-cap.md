# Fourier heat flow from an exponential profile and a quadratic cap

Consider the bounded classical solution on the line of $u_t=D u_{xx}$ for $t>0$, continuous up to the initial temperature $u(x,0)=g(x)$. For each of the two pairs $(D,g)$ below the solution has the cosine integral

$$u(x,t)=\frac1\pi\int_0^\infty W(\xi)e^{-D\xi^2t}\cos(x\xi)\,d\xi.$$

For $D=4$ and $g(x)=e^{-|x|}$, the weight is $W(\xi)=2/(1+\xi^2)$. For $D=1$ and $g(x)=\max(1-x^2,0)$, the weight is

$$W(\xi)=4\frac{\sin\xi-\xi\cos\xi}{\xi^3}\quad(\xi>0),\qquad W(0)=\frac43.$$

Here $\xi$ is angular frequency. Both formulas recover the continuous data also at their corners.

## Depends on

- [Classical time derivative](../../../../function-spaces/sobolev-classes-on-space-time-cylinders/time-deriv.md)
- [Bochner integral](../../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md)

## Proof depends on

- [Integral of a derivative on an ordered interval](../../../../real-functions/integration/integral-of-a-derivative-on-an-ordered-interval.md)
- [Fourier inversion formula](../../../../harmonic-analysis/fourier-transform/fourier-inv-fourier-eq.md)
- [Dominated convergence theorem along a countably generated filter](../../../../../MeasureTheory/integration/convergence-theorems-and-modes-of-convergence/dominated-convergence-theorem/dominated-convergence-theorem-along-a-countably-generated-filter.md)
- [Uniqueness for the heat equation under a Gaussian growth bound](../heat-equation-on-euclidean-space/uniqueness-under-gaussian-growth.md)

## Expansion

A good expansion links:

- A page for the Fourier transform of $e^{-|x|}$ with angular frequency: $2/(1+\xi^2)$.
- A page for the Fourier transform of $\max(1-x^2,0)$ with angular frequency: $4(\sin\xi-\xi\cos\xi)/\xi^3$ for $\xi\ne0$ and $4/3$ at $\xi=0$.
- A page for the cosine form of Fourier inversion for an even continuous integrable function with integrable transform, holding at every point (Ivrii, §5.1.3, (5.1.11)–(5.1.13), p. 179, for the normalization).
- A page stating that, for an even integrable weight $W$, the cosine integral $\frac1\pi\int_0^\infty W(\xi)e^{-D\xi^2t}\cos(x\xi)\,d\xi$ is a bounded classical solution of $u_t=Du_{xx}$, continuous up to $t=0$.
- [Fourier inversion formula](../../../../harmonic-analysis/fourier-transform/fourier-inv-fourier-eq.md), for recovering the data at $t=0$.
- [Parameter derivative of an integral under a dominated derivative](../../../../../MeasureTheory/integration/differentiation-under-the-integral-sign/parameter-derivative-of-an-integral-under-a-dominated-derivative.md), for the derivatives in $t$ and $x$.
- [Dominated convergence theorem along a countably generated filter](../../../../../MeasureTheory/integration/convergence-theorems-and-modes-of-convergence/dominated-convergence-theorem/dominated-convergence-theorem-along-a-countably-generated-filter.md), for continuity of the integral.
- [Uniqueness for the heat equation under a Gaussian growth bound](../heat-equation-on-euclidean-space/uniqueness-under-gaussian-growth.md), for uniqueness among bounded solutions.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=217), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §5.3, Problem 5(b,c), printed p. 207, for the two initial-value problems; §5.1.3, (5.1.11)–(5.1.13), p. 179, for the normalization of the cosine integral.

The main result is derived here.
