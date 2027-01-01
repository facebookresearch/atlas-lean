# Power sums from the boundary logarithm

Let $P(z)=\prod_{j=1}^N(z-e^{i\theta_j})$, with $N\ge1$ and $\theta_j\in\mathbb R$, allowing repetitions. For each nonzero integer $k$,

$$
\sum_{j=1}^N e^{ik\theta_j}=-\frac{|k|}{\pi}\int_0^{2\pi}e^{ikt}\log|P(e^{it})|\,dt.
$$

The logarithm in the integral is the ordinary real logarithm of the modulus, not its positive part. Assign it value zero at the finitely many root angles.

## Depends on

- [Polynomials in one variable over a semiring](../../../polynomials/univariate-polynomial-arithmetic/polynomial-ring.md)
- [Sum root Multiplicity eq nat Degree](../../../../Analysis/complex-analysis/cauchy-theory/meromorphic-functions-on-the-riemann-sphere/sum-root-multiplicity-eq-nat-degree.md)
- [Fourier characters of the circle of length 2π at real points](../../../../Analysis/harmonic-analysis/fourier-series/convergence-of-fourier-series/fourier-coe-two-pi.md)
- [Real logarithm](../../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-logarithm/log.md)
- [Modulus of a complex number](../../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/the-principal-logarithm-of-a-product/modulus-in-cartesian-coordinates.md)
- [Oriented interval integral](../../../../MeasureTheory/integration/interval-circle-and-periodic-integrals/oriented-interval-integral.md)

## Proof depends on

- [Orthonormality of the circle characters](../../../../Analysis/harmonic-analysis/fourier-series/fourier-basis-of-the-circle/orthonormal.md)
- [Integrating the logarithm around a circle](../../../../Analysis/complex-analysis/cauchy-theory/isolated-singularities-laurent-series-and-residues/circle-integrability-of-a-meromorphic-logarithmi/integrating-the-logarithm-around-a-circle.md), for each linear factor.
- [Real logarithm of a finite product](../../../../Economics/asset-pricing-and-financial-risk/part-01/asset-and-portfolio-returns/total-log-return-eq-sum.md), away from the root angles.
- [Interval integral of a finite sum](../../../../MeasureTheory/integration/interval-circle-and-periodic-integrals/interval-integrals/interval-integral-of-a-finite-sum.md)
- [Circle Fourier coefficients over any period](../../../../Analysis/harmonic-analysis/fourier-series/convergence-of-fourier-series/regularity-and-divergence-of-fourier-sums/circle-fourier-coefficients-over-any-period.md), for the shift of a root to the angle zero.
- [Reversing an interval by reflection](../sparse-coefficient-bounds-from-mahler-measure/reflection-of-an-interval-integral.md), for the sine part of the integral.
- [The function $t \mapsto -t \log t$ is continuous](../../../../Dynamics/ergodic-theory/entropy-of-factors-and-processes/pinsker-factor/entropy-of-finite-partitions/continuity-of-neg-mul-log.md), for the values at the two endpoints.
- [Integral of a derivative on an ordered interval](../../../../Analysis/real-functions/integration/integral-of-a-derivative-on-an-ordered-interval.md)
- [Values of the Dirichlet kernel on the whole circle](../../../../Analysis/harmonic-analysis/fourier-series/convergence-of-fourier-series/dirichlet-kernel-on-the-whole-circle.md), for the cosine expansion of $\sin(kt)\cot(t/2)$.

## Sources

- K. Soundararajan, [*Equidistribution of Zeros of Polynomials*](https://arxiv.org/pdf/1802.06506v1), §4, Lemma 4, (3) and (5)–(6), pp. 6–7. The [arXiv listing](https://arxiv.org/abs/1802.06506v1) states the paper was to appear in the *American Mathematical Monthly* (arXiv:1802.06506v1, listing read 19 December 2026).
- Mathlib: [circleIntegrable_log_norm_sub_const](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/SpecialFunctions/Integrability/Log.lean#L175 "circleIntegrable_log_norm_sub_const") for each linear factor.
