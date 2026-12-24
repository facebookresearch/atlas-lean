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

- [The Fourier coefficient of a convolution](convolution-coefficients/fourier-coeff-convolution.md)
- [Uniform convergence from summable Fourier coefficients](../convergence-of-fourier-series/uniform-sum-from-summable-fourier-coefficients.md)
- [Fourier coefficients determine a continuous function](uniqueness-of-fourier-coefficients/eq-of-fourier-coeff-eq.md)
- The Fourier coefficients of an interval indicator, uniform continuity of a continuous periodic function and the absolutely convergent cosine series for $|\sin x|$.

## Expansion

Compute the nonzero modes using the endpoints of the arc. Separate the initial summability estimate from the sharper maximum bound. Pair the positive and negative modes and justify exchanging the two absolutely convergent sums in the expansion of $|\sin x|$. Track the uses of nonnegativity of the coefficients and of the function itself separately.

## Sources

- K. Soundararajan, [*Equidistribution of Zeros of Polynomials*](https://arxiv.org/pdf/1802.06506v1), §4, Lemma 6 and its proof, pp. 8–10. The [arXiv listing](https://arxiv.org/abs/1802.06506v1) states the paper was to appear in the *American Mathematical Monthly* (arXiv:1802.06506v1, listing read 19 December 2026).
