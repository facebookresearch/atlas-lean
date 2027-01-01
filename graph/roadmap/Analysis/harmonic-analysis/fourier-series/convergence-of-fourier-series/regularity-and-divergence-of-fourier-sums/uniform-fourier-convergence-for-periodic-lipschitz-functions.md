# Uniform Fourier convergence for periodic Lipschitz functions

Let $f:\mathbb R\to\mathbb C$ have period $2\pi$. Suppose there is a finite $L\ge0$ such that $|f(s)-f(t)|\le L|s-t|$ for every $s,t\in[-\pi,\pi]$. Define the coefficients and symmetric partial sums by

$$
\widehat f(k)=\frac{1}{2\pi}\int_{-\pi}^{\pi} f(t)e^{-ikt}\,dt,
\qquad S_N f(x)=\sum_{k=-N}^{N}\widehat f(k)e^{ikx}.
$$

Then the error tends to zero uniformly on one period:

$$
\lim_{N\to\infty}\sup_{x\in[-\pi,\pi]}|S_N f(x)-f(x)|=0.
$$

## Depends on

- [Symmetric Fourier partial sums](../fourier-partial-sum.md)
- [Bochner integral](../../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md)

## Proof depends on

- [Sine and cosine decomposition of the weighted Dirichlet kernel](weighted-dirichlet-kernel-decomposition.md)

## Expansion

Use the sine and cosine decomposition of the weighted Dirichlet kernel from Kinnunen, §2.10, proof of Theorem 2.49, pp. 34–35, to split the centered Fourier error into two oscillatory integrals. The remaining step for Remark 2.50(1) is to prove that these integrals tend to zero uniformly in the center $x\in[-\pi,\pi]$, using the Lipschitz bound and accounting for shifts across the endpoints of the period.

## Sources

- Juha Kinnunen, *Partial Differential Equations*, Aalto University, 2025, [§2.10, Remark 2.50(1), p. 35](https://math.aalto.fi/~jkkinnun/files/pde.pdf#page=38) (uniform convergence, stated without proof).
- Kinnunen, [§2.3, Definition 2.18 and Remark 2.19(1), pp. 15–16](https://math.aalto.fi/~jkkinnun/files/pde.pdf#page=18) (coefficients and symmetric sums); [§2.1, (2.1), p. 7](https://math.aalto.fi/~jkkinnun/files/pde.pdf#page=10) (period convention).

## Related topics

- [Uniform convergence of the Fourier series of a $C^1$ periodic function](../../absolutely-convergent-fourier-series/has-sum-fourier-series-of-has-deriv-at.md)
- [Fejér's theorem](../fejer.md)
