# Cosine integral of the Gaussian

For every real number $x$, the function $\xi\mapsto e^{-\xi^2/2}\cos(x\xi)$ is Lebesgue integrable on $[0,\infty)$, and

$$\int_0^\infty e^{-\xi^2/2}\cos(x\xi)\,d\xi=\sqrt{\frac{\pi}{2}}\,e^{-x^2/2}.$$

## Depends on

- [Bochner integral](../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md): the integral is the Lebesgue integral over $[0,\infty)$.
- [Power series of the exponential function](../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-exponential-power-series.md): the real exponential.
- [Complex cosine](../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/complex-cosine.md): at real arguments.
- [Real square root](../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-square-root/sqrt.md)
- [Lebesgue measure on the real line](../../../MeasureTheory/lebesgue-measure/lebesgue-measure-on-euclidean-spaces/lebesgue-measure-on-the-real-line/lebesgue-measure.md)

## Proof depends on

- [Fourier transform of a Gaussian on a real inner product space](../time-frequency-representations/gaussian-fourier-transform.md): with $V=\mathbb R$ and $b=1/2$.
- [Gaussian integral](../../real-functions/integration/elementary-derivatives-and-integrals/integrable-and-integral-gaussian.md): integrability of $e^{-\xi^2/2}$, which bounds the integrand.
- [Complex exponential in real coordinates](../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/complex-exponential-in-real-coordinates.md): $e^{-i\theta}=\cos\theta-i\sin\theta$ for real $\theta$.
- [Passing a continuous linear map through a Bochner integral](../../../MeasureTheory/integration/bochner-integration-and-integrability/continuous-linear-maps-commute-with-integration/passing-a-continuous-linear-map-through-a-bochne.md): the real part, a continuous real-linear map, passes through the integral of an integrable complex function.
- Invariance of Lebesgue measure on $\mathbb R$ under $\xi\mapsto-\xi$, so that the integral of an even integrable function over $\mathbb R$ is twice its integral over $[0,\infty)$; on $V=\mathbb R$ the normalized measure is Lebesgue measure (plain text).

## Expansion

- Formalize the cosine integral of the Gaussian from the Fourier transform of the Gaussian.

## Sources

- The result is derived here.
