# Everywhere Fourier divergence for an integrable function

There exists a Lebesgue integrable $f:[-\pi,\pi]\to\mathbb C$ whose Fourier series diverges at every point. More precisely, write

$$
\widehat f(k)=\frac{1}{2\pi}\int_{-\pi}^{\pi} f(t)e^{-ikt}\,dt,
\qquad S_N f(x)=\sum_{k=-N}^{N}\widehat f(k)e^{ikx}.
$$

For each $x\in[-\pi,\pi]$, the sequence $(S_N f(x))_{N\ge0}$ has no finite limit.

## Depends on

- [Symmetric Fourier partial sums](../fourier-partial-sum.md): for this interval convention, periodize the restriction to $[-\pi,\pi)$ to compute the coefficients. Changing a value at an endpoint does not affect the integral, and the trigonometric partial sums themselves have the same value at $-\pi$ and $\pi$.
- [The space $L^p$ of a measure](../../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)
- [Bochner integral](../../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md)

## Proof depends on

- [The Fejér kernel](../../summability-kernels/fej-r-kernel-and-fej-r-s-theorem/fejer-kernel.md)
- [Continuity of the Fejér kernel](../../summability-kernels/fej-r-kernel-and-fej-r-s-theorem/fejer-kernel-continuous.md)
- [The Fejér kernel has $L^1$ norm one](../../summability-kernels/fej-r-kernel-and-fej-r-s-theorem/integral-norm-fejer-kernel.md)
- [Fourier characters at a difference](../../summability-kernels/fej-r-kernel-and-fej-r-s-theorem/fourier-sub-eq.md)
- [Integral of a Fourier character](../../summability-kernels/fej-r-kernel-and-fej-r-s-theorem/integral-fourier.md)
- [The alternating harmonic series is not absolutely summable](../../../../sequences-and-series/convergence/alternating-harmonic-series/not-summable-abs-alternating-harmonic.md)
- [Multiplication by a character shifts Fourier coefficients](../../fourier-coefficients/fourier-coefficients-of-products-on-the-circle/fourier-coeff-modulate.md)
- [Geometric series convergence](../../../../sequences-and-series/convergence/limits-of-specific-sequences-and-partial-sums/geometric-series-convergence.md)
- [$L^p$ is complete for $1\le p\le\infty$](../../../../../MeasureTheory/lp-spaces/completeness-of-lp-spaces/inst-complete-space.md)
- [A Fourier coefficient is bounded by the $L^1$ norm](../../fourier-coefficients/riemann-lebesgue-lemma/norm-fourier-coeff-le-integral-norm.md)
- [From one period of Lebesgue measure to circle measure](circle-measure-from-one-period.md)
- [Circle Fourier coefficients over any period](circle-fourier-coefficients-over-any-period.md)

## Expansion

Attach a construction of Kolmogorov’s integrable function with everywhere divergent symmetric sums, recorded in Kinnunen, §2.10, Remark 2.51(1), p. 36.

The missing step is to construct a $2\pi$-periodic trigonometric polynomial $P$ of arbitrarily small $L^1$ norm on $[-\pi,\pi]$ with all frequencies above any prescribed cutoff, such that for every $x\in[-\pi,\pi]$ some integers $N>M\ge0$ satisfy $|S_N P(x)-S_M P(x)|>1$.

## Sources

- Juha Kinnunen, *Partial Differential Equations*, Aalto University, 2025, [§2.10, Remark 2.51(1), p. 36](https://math.aalto.fi/~jkkinnun/files/pde.pdf#page=39) (Kolmogorov’s everywhere-divergent example, stated without a construction); [§2.3, Definition 2.18, p. 15](https://math.aalto.fi/~jkkinnun/files/pde.pdf#page=18) (sums).

## Related topics

- [Divergence of Fourier sums on a countable dense set](divergence-of-fourier-sums-on-a-countable-dense-set.md)
- [Carleson's theorem](../carleson-ae-tendsto.md)
