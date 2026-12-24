# A discrepancy estimate for continuous tests of root angles

Let $P(z)=\prod_{j=1}^N(z-e^{i\theta_j})$, with $N\ge1$ and real angles listed with multiplicity. Let $g$ be a continuous real-valued $2\pi$-periodic function with

$$
\widehat g(k)=\frac{1}{2\pi}\int_0^{2\pi}g(t)e^{-ikt}\,dt,
\qquad \sum_{k\in\mathbb Z}|k\widehat g(k)|<\infty.
$$

Put $G=\max_t\left|\sum_{k\in\mathbb Z}|k|\widehat g(k)e^{ikt}\right|$. Then

$$
\left|\sum_{j=1}^N g(\theta_j)-N\widehat g(0)\right|\le 4G h(P),
$$

where $h$ denotes the positive logarithmic mean.

## Depends on

- [The positive logarithmic mean of a monic polynomial](positive-logarithmic-mean.md)
- [Fourier coefficient on the additive circle](../../../../Analysis/harmonic-analysis/fourier-series/fourier-basis-of-the-circle/coefficient.md)
- [Fourier characters of the circle of length 2π at real points](../../../../Analysis/harmonic-analysis/fourier-series/convergence-of-fourier-series/fourier-coe-two-pi.md)

## Proof depends on

- [Uniform convergence from summable Fourier coefficients](../../../../Analysis/harmonic-analysis/fourier-series/convergence-of-fourier-series/uniform-sum-from-summable-fourier-coefficients.md)
- [Power sums from the boundary logarithm](power-sums-from-the-boundary-logarithm.md)
- [Absolute mean of the boundary logarithm for roots on the circle](absolute-mean-of-the-boundary-logarithm.md)
- Interchange of the weighted Fourier series with integration against an integrable function, and the integral triangle inequality.

## Expansion

Separate the zero frequency from the uniformly convergent Fourier expansion. Apply the power-sum identity to the remaining modes. Justify integration by domination using the summable weighted coefficients and the absolute boundary logarithm. Take the maximum of the weighted series only after combining the modes.

## Sources

- K. Soundararajan, [*Equidistribution of Zeros of Polynomials*](https://arxiv.org/pdf/1802.06506v1), §4, Proposition 5 and its proof, pp. 7–8. The [arXiv listing](https://arxiv.org/abs/1802.06506v1) states the paper was to appear in the *American Mathematical Monthly* (arXiv:1802.06506v1, listing read 19 December 2026).
