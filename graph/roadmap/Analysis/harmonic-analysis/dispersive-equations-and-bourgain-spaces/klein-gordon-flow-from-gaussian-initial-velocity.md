# Klein–Gordon flow from Gaussian initial velocity

Consider the one-dimensional Klein–Gordon equation $u_{tt}=u_{xx}-4u$ on the whole line with zero initial displacement and initial velocity $u_t(x,0)=e^{-x^2/2}$. Its classical solution, twice continuously differentiable in $(x,t)\in\mathbb R^2$, is the cosine integral

$$u(x,t)=\sqrt{\frac{2}{\pi}}\int_0^\infty e^{-\xi^2/2}\cos(x\xi)\,\frac{\sin(t\sqrt{\xi^2+4})}{\sqrt{\xi^2+4}}\,d\xi.$$

Here $\xi$ is angular frequency. The $4$ in the equation enters the square root as a constant, not as a coefficient of $\xi^2$.

## Depends on

- [Classical time derivative](../../function-spaces/sobolev-classes-on-space-time-cylinders/time-deriv.md): the initial velocity is the time derivative at fixed position.
- [Bochner integral](../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md): the real cosine integral is absolutely convergent with respect to Lebesgue measure.
- [The one-dimensional Klein–Gordon equation on the whole line](one-dimensional-klein-gordon-equation.md): with $m=2$; classical solution, initial displacement and initial velocity.
- [Power series of the exponential function](../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-exponential-power-series.md): the real exponential.
- [Complex cosine](../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/complex-cosine.md): at real arguments.
- [Complex sine](../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/complex-sine.md): at real arguments.
- [Real square root](../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-square-root/sqrt.md)

## Proof depends on

- [Uniqueness of classical solutions of the one-dimensional Klein–Gordon equation](uniqueness-for-the-one-dimensional-klein-gordon-equation.md): with $m=2$, so the cosine integral is the classical solution.
- [Cosine integral of the Gaussian](cosine-integral-of-the-gaussian.md): the initial velocity of the cosine integral.
- [Parameter derivative of an integral under a dominated derivative](../../../MeasureTheory/integration/differentiation-under-the-integral-sign/parameter-derivative-of-an-integral-under-a-dominated-derivative.md): differentiation under the integral sign in $x$ and $t$, up to order two.
- [Dominated convergence theorem along a countably generated filter](../../../MeasureTheory/integration/convergence-theorems-and-modes-of-convergence/dominated-convergence-theorem/dominated-convergence-theorem-along-a-countably-generated-filter.md): continuity in $(x,t)$ of the differentiated integrals.
- [Gaussian integral](../../real-functions/integration/elementary-derivatives-and-integrals/integrable-and-integral-gaussian.md): integrability of $e^{-\xi^2/4}$, which dominates every differentiated integrand up to a constant.
- [Fréchet derivative of a composition](../../calculus-in-normed-spaces/frechet-derivatives/fr-chet-differentiability/composition.md): the chain rule for $\cos(x\xi)$ and $\sin(t\sqrt{\xi^2+4})$.
- [Complex derivative of sine](../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/identities-for-complex-sine-and-cosine/complex-derivative-of-sine.md)
- [Complex derivative of cosine](../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/identities-for-complex-sine-and-cosine/complex-derivative-of-cosine.md)
- [Complex sine on the real axis](../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/identities-for-complex-sine-and-cosine/complex-sine-on-the-real-axis.md): the real sine and its derivative from the complex ones.
- [Complex cosine on the real axis](../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/identities-for-complex-sine-and-cosine/complex-cosine-on-the-real-axis.md): the real cosine and its derivative from the complex ones.
- The boundedness of $(1+\xi)^2e^{-\xi^2/4}$ on $[0,\infty)$ (plain text).

## Expansion

- Check the equation, its mass coefficient and the initial data against Victor Ivrii, *Partial Differential Equations*, §5.3, Problem 5(d), printed p. 207.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=217), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §5.3, Problem 5(d), printed p. 207, for the equation, its mass coefficient and the initial data, which the book poses as an exercise. The main result is derived here.
