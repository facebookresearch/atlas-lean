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
- [Oriented interval integral](../../../../MeasureTheory/integration/interval-circle-and-periodic-integrals/oriented-interval-integral.md)

## Proof depends on

- [Uniform convergence from summable Fourier coefficients](../../../../Analysis/harmonic-analysis/fourier-series/convergence-of-fourier-series/uniform-sum-from-summable-fourier-coefficients.md)
- [Power sums from the boundary logarithm](power-sums-from-the-boundary-logarithm.md)
- [Absolute mean of the boundary logarithm for roots on the circle](absolute-mean-of-the-boundary-logarithm.md)
- [Circle Fourier coefficients over any period](../../../../Analysis/harmonic-analysis/fourier-series/convergence-of-fourier-series/regularity-and-divergence-of-fourier-sums/circle-fourier-coefficients-over-any-period.md), for the integral that defines $\widehat g(k)$.
- [Uniform limits of continuous functions are continuous](../../../../Topology/uniform-spaces/uniform-limit-theorem.md), so that the maximum $G$ exists.
- [Integrating the logarithm around a circle](../../../../Analysis/complex-analysis/cauchy-theory/isolated-singularities-laurent-series-and-residues/circle-integrability-of-a-meromorphic-logarithmi/integrating-the-logarithm-around-a-circle.md), for $\log|P(e^{it})|$.
- [Interval integral of a finite sum](../../../../MeasureTheory/integration/interval-circle-and-periodic-integrals/interval-integrals/interval-integral-of-a-finite-sum.md)
- [Dominated convergence theorem along a countably generated filter](../../../../MeasureTheory/integration/convergence-theorems-and-modes-of-convergence/dominated-convergence-theorem/dominated-convergence-theorem-along-a-countably-generated-filter.md), for the exchange of the weighted Fourier series with the integral.
- [Norm bound on an interval in either orientation](../../../../Analysis/harmonic-analysis/real-variable-methods/fractional-maximal-averages-of-sobolev-gradients/absolute-bound-for-an-oriented-integral.md)
- [Monotonicity of the integral of integrable functions](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral-mono.md)

## Sources

- K. Soundararajan, [*Equidistribution of Zeros of Polynomials*](https://arxiv.org/pdf/1802.06506v1), §4, Proposition 5 and its proof, pp. 7–8. The [arXiv listing](https://arxiv.org/abs/1802.06506v1) states the paper was to appear in the *American Mathematical Monthly* (arXiv:1802.06506v1, listing read 19 December 2026).
