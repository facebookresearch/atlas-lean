# Mean zero and variance $1/(2h)$ of the normalized density proportional to $e^{-hx^2}$

Let $h>0$. If a function $\rho(x)=Ke^{-hx^2}$ with a constant $K>0$ is a probability density on $\mathbb R$, then $K=\sqrt{h/\pi}$. The density $\rho_h(x)=\sqrt{h/\pi}\,e^{-hx^2}$ has finite second moment, mean $0$ and variance $1/(2h)$, in the sense of [Mean and variance of a probability density on the real line](mean-and-variance-of-a-probability-density-on-the-real-line.md).

## Depends on

- [Mean and variance of a probability density on the real line](mean-and-variance-of-a-probability-density-on-the-real-line.md)
- [Power series of the exponential function](../../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-exponential-power-series.md): the real exponential.
- [Real square root](../../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-square-root/sqrt.md)
- The number $\pi$ (plain text).

## Proof depends on

- [Gaussian integral](../../../../Analysis/real-functions/integration/elementary-derivatives-and-integrals/integrable-and-integral-gaussian.md): $\int_{\mathbb R}e^{-hx^2}\,dx=\sqrt{\pi/h}$.
- [Gaussian (normal) distribution on the real line](../../../../Probability/distributions/continuous/gaussian-and-log-normal-laws/normal-distribution-on-the-real-line/gaussian-distribution-on-the-real-line.md): with mean $0$ and variance parameter $v=1/(2h)$, its density is $\rho_h$.
- [Expectation of the real Gaussian coordinate](../../../../Probability/distributions/continuous/gaussian-and-log-normal-laws/normal-distribution-on-the-real-line/expectation-of-the-real-gaussian-coordinate.md): the coordinate has expectation $0$.
- [Variance of the coordinate under a real Gaussian law](../../../../Probability/distributions/continuous/gaussian-and-log-normal-laws/normal-distribution-on-the-real-line/variance-of-the-real-gaussian-coordinate.md)
- [Variance as the integral of the squared deviation](../../../../Probability/moments/variances-and-covariances/variance-as-the-integral-of-the-squared-deviation.md)
- [Integrability of Gaussian moments of bounded data](../../../real-functions/integration/evaluations-of-definite-and-improper-integrals/gaussian-integrals-with-exponential-weights/integrable-gaussian-moment.md): with $f=1$, $n=1,2$ and $(a,b)=(h,0)$, so $x\rho_h(x)$ and $x^2\rho_h(x)$ are integrable and the second moment is finite.
- [Integrating against a measure with a density](../../../../MeasureTheory/absolute-continuity-densities/measures-with-a-density/lintegral-with-density-eq-lintegral-mul.md): $\int x^2\,d\gamma=\int x^2\rho_h(x)\,dx$ as extended nonnegative integrals.
- [Integral of a nonnegative integrable function](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/of-real-integral-eq-lintegral-of-real.md): to pass between those and Bochner integrals.
- [Change of variables on an injective differentiable image](../../../real-functions/multivariable-calculus/integration-in-several-variables/change-of-variables-on-an-injective-differentiable-image.md): with $f(x)=-x$ on $S=\mathbb R$, so $\int x\rho_h(x)\,dx=-\int x\rho_h(x)\,dx=0$.

## Expansion

- Formalize the normalization, mean and variance of $\sqrt{h/\pi}\,e^{-hx^2}$.

## Sources

- The result is derived here.
