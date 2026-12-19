# Klein–Gordon flow from Gaussian initial velocity

Consider the one-dimensional Klein–Gordon equation $u_{tt}=u_{xx}-4u$ on the whole line with zero initial displacement and initial velocity $u_t(x,0)=e^{-x^2/2}$. Its classical solution, twice continuously differentiable in $(x,t)\in\mathbb R^2$, is the cosine integral

$$u(x,t)=\sqrt{\frac{2}{\pi}}\int_0^\infty e^{-\xi^2/2}\cos(x\xi)\,\frac{\sin(t\sqrt{\xi^2+4})}{\sqrt{\xi^2+4}}\,d\xi.$$

Here $\xi$ is angular frequency. The $4$ in the equation enters the square root as a constant, not as a coefficient of $\xi^2$.

## Depends on

- [Classical time derivative](../../function-spaces/sobolev-classes-on-space-time-cylinders/time-deriv.md): the initial velocity is the time derivative at fixed position.
- [Bochner integral](../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md): the real cosine integral is absolutely convergent with respect to Lebesgue measure.

## Proof depends on

- [Fourier transform of a Gaussian on a real inner product space](../time-frequency-representations/gaussian-fourier-transform.md): the cosine integral of the Gaussian.
- [Dominated convergence theorem along a countably generated filter](../../../MeasureTheory/integration/convergence-theorems-and-modes-of-convergence/dominated-convergence-theorem/dominated-convergence-theorem-along-a-countably-generated-filter.md): differentiation under the integral sign.
- [Finite speed of propagation and domain of dependence for the wave equation](../../partial-differential-equations/riemann-problem-for-hyperbolic-systems/linear-hyperbolic-and-symmetric-systems/finite-speed-of-propagation-for-wave-equation.md): the energy argument on backward cones, for uniqueness.

## Expansion

A good expansion links:

- a page for the one-dimensional Klein–Gordon equation $u_{tt}=u_{xx}-m^2u$ on the whole line;
- uniqueness of twice continuously differentiable solutions of that equation on $\mathbb R^2$ with given initial displacement and initial velocity;
- differentiation under the integral sign with an integrable bound on the derivative that does not depend on the parameter;
- the cosine integral of the Gaussian, $\int_0^\infty e^{-\xi^2/2}\cos(x\xi)\,d\xi=\sqrt{\pi/2}\,e^{-x^2/2}$.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=217), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §5.3, Problem 5(d), printed p. 207, for the equation, its mass coefficient and the initial data, which the book poses as an exercise. The main result is derived here.
