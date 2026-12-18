# Fourier heat flow from an exponential profile and a quadratic cap

Consider the bounded classical solution on the line of $u_t=D u_{xx}$ for $t>0$, continuous up to the initial temperature $u(x,0)=g(x)$. For each of the two pairs $(D,g)$ below the solution has the cosine integral

$$u(x,t)=\frac1\pi\int_0^\infty W(\xi)e^{-D\xi^2t}\cos(x\xi)\,d\xi.$$

For $D=4$ and $g(x)=e^{-|x|}$, the weight is $W(\xi)=2/(1+\xi^2)$. For $D=1$ and $g(x)=\max(1-x^2,0)$, the weight is

$$W(\xi)=4\frac{\sin\xi-\xi\cos\xi}{\xi^3}\quad(\xi>0),\qquad W(0)=\frac43.$$

Here $\xi$ is angular frequency. Both formulas recover the continuous data also at their corners.

## Depends on

- [Classical time derivative](../../../function-spaces/sobolev-classes-on-space-time-cylinders/time-deriv.md)
- [Bochner integral](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md)

## Proof depends on

- [Integral of a derivative on an ordered interval](../../../real-functions/integration/integral-of-a-derivative-on-an-ordered-interval.md)
- [Fourier inversion formula](../../../harmonic-analysis/fourier-transform/fourier-inv-fourier-eq.md)
- [Dominated convergence theorem along a countably generated filter](../../../../MeasureTheory/integration/dominated-convergence-theorem/dominated-convergence-theorem-along-a-countably-generated-filter.md)
- [Uniqueness for the heat equation under a Gaussian growth bound](../heat-equation-on-euclidean-space/uniqueness-under-gaussian-growth.md)

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=217), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §5.3, Problem 5(b,c), printed p. 207, for the two initial-value problems; §5.1.3, (5.1.11)–(5.1.13), p. 179, for the normalization of the cosine integral.

The main result is derived here.
