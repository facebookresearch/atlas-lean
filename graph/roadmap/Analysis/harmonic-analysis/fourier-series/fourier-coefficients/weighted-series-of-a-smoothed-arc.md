# A weighted Fourier bound for a smoothed arc

Let $I$ be an arc on the unit circle, and let $K$ be a continuous nonnegative $2\pi$-periodic function. Write $\widehat f(k)=(2\pi)^{-1}\int_0^{2\pi} f(t)e^{-ikt}\,dt$. Suppose all $\widehat K(k)$ are real and nonnegative and $\sum_{k\in\mathbb Z}\widehat K(k)<\infty$. Put

$$
g(t)=\frac{1}{2\pi}\int_0^{2\pi}\mathbf1_I(e^{iu})K(t-u)\,du.
$$

Then $g$ is continuous, $\sum_{k\in\mathbb Z}|k\widehat g(k)|<\infty$ and

$$
\max_t\left|\sum_{k\in\mathbb Z}|k|\widehat g(k)e^{ikt}\right|\le\frac{2}{\pi^2}K(0).
$$

## Depends on

- [Fourier coefficient on the additive circle](../fourier-basis-of-the-circle/coefficient.md)
- [Fourier characters of the circle of length 2π at real points](../convergence-of-fourier-series/fourier-coe-two-pi.md)
- [Convolution of two integrable circle functions](convolution-coefficients/integrable-convolution-circle-bound.md)

## Proof depends on

- [Fourier coefficients of the indicator of an arc](coefficients-of-the-indicator-of-an-arc.md), for the nonzero modes and the summability
- [The Fourier coefficient of a convolution](convolution-coefficients/fourier-coeff-convolution.md)
- [A sum of absolute sines against the Fourier coefficients of a function](absolute-sine-sum-with-nonnegative-coefficients.md), for the bound of the maximum
- A continuous periodic function is uniformly continuous (Mathlib, `CompactSpace.uniformContinuous_of_continuous` on the circle), for the continuity of $g$

## Sources

- K. Soundararajan, [*Equidistribution of Zeros of Polynomials*](https://arxiv.org/pdf/1802.06506v1), §4, Lemma 6 and its proof, pp. 8–10. Published version: *American Mathematical Monthly* **126** (2019), no. 3, <https://doi.org/10.1080/00029890.2019.1546078>. The [arXiv listing](https://arxiv.org/abs/1802.06506v1) states the paper was to appear in the *American Mathematical Monthly* (arXiv:1802.06506v1, listing read 19 December 2026).
