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

## Expansion

Attach a construction of Kolmogorov’s integrable function with everywhere divergent symmetric sums, recorded in Kinnunen, §2.10, Remark 2.51(1), p. 36.

## Sources

- Juha Kinnunen, *Partial Differential Equations*, Aalto University, 2025, [§2.10, Remark 2.51(1), p. 36](https://math.aalto.fi/~jkkinnun/files/pde.pdf#page=39) (Kolmogorov’s everywhere-divergent example, stated without a construction); [§2.3, Definition 2.18, p. 15](https://math.aalto.fi/~jkkinnun/files/pde.pdf#page=18) (sums).

## Related topics

- [Divergence of Fourier sums on a countable dense set](divergence-of-fourier-sums-on-a-countable-dense-set.md)
- [Carleson's theorem](../carleson-ae-tendsto.md)
