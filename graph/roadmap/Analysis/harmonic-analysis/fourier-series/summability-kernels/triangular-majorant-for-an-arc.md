# A triangular convolution majorant for an arc

Fix $0<\delta<\pi$ and an arc $I$ on the unit circle. Widen it by $\delta$ at each end to form $I_\delta$, using the full circle when $|I|+2\delta\ge2\pi$. Define the $2\pi$-periodic triangular kernel by

$$
K_\delta(t)=\frac{2\pi}{\delta^2}\max(\delta-|t|,0)\qquad(-\pi<t\le\pi).
$$

Its Fourier coefficients for normalized circle measure are $\widehat K_\delta(0)=1$ and

$$
\widehat K_\delta(k)=\left(\frac{\sin(k\delta/2)}{k\delta/2}\right)^2\qquad (k\in\mathbb Z\setminus\{0\}).
$$

The normalized convolution $g(t)=(2\pi)^{-1}\int_0^{2\pi}\mathbf1_{I_\delta}(e^{iu})K_\delta(t-u)\,du$ is nonnegative and equals one for $e^{it}\in I$. Its mean is

$$
\widehat g(0)=\frac{|I_\delta|}{2\pi}\le\frac{|I|+2\delta}{2\pi}.
$$

## Depends on

- [Fourier coefficient on the additive circle](../fourier-basis-of-the-circle/coefficient.md)
- [Convolution of two integrable circle functions](../fourier-coefficients/convolution-coefficients/integrable-convolution-circle-bound.md)
- [Normalized Haar measure on the additive circle](../fourier-basis-of-the-circle/normalized-haar.md)

## Proof depends on

- [The Fourier coefficient of a convolution](../fourier-coefficients/convolution-coefficients/fourier-coeff-convolution.md)
- Integration of the two linear pieces against a Fourier character and the double-angle formula for cosine.
- The support of the periodic triangular kernel and the length of the widened arc, including the full-circle case.

## Expansion

Compute the mass at frequency zero separately from the nonzero coefficients. Formalize widening across the cut of a period and check the majorant at both endpoints. Treat a full widened circle separately when bounding the mean.

## Sources

- K. Soundararajan, [*Equidistribution of Zeros of Polynomials*](https://arxiv.org/pdf/1802.06506v1), §5, the kernel, Fourier coefficients, majorant and zero mode following (9), pp. 10–11. The [arXiv listing](https://arxiv.org/abs/1802.06506v1) states the paper was to appear in the *American Mathematical Monthly* (arXiv:1802.06506v1, listing read 19 December 2026).
