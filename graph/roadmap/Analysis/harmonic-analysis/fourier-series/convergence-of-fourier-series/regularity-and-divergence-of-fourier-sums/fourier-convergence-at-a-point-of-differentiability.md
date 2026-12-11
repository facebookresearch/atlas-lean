# Fourier convergence at a point of differentiability

Let $f:\mathbb R\to\mathbb C$ be continuous with period $2\pi$, and fix $x_0\in[-\pi,\pi]$. Suppose $f$ is differentiable as a function of its real argument at $x_0$ (at an endpoint, use the periodic function on the line). For each integer $k$ and nonnegative integer $N$, use

$$
\widehat f(k)=\frac{1}{2\pi}\int_{-\pi}^{\pi} f(t)e^{-ikt}\,dt,
\qquad S_N f(x)=\sum_{k=-N}^{N}\widehat f(k)e^{ikx}.
$$

Then $S_N f(x_0)\to f(x_0)$ as $N\to\infty$.

## Depends on

- [Symmetric Fourier partial sums](../fourier-partial-sum.md)
- [Continuous map between topological spaces](../../../../../Topology/topological-spaces/continuous-map.md)
- [Fréchet derivative at a point](../../../../calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md)
- [Bochner integral](../../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md)

## Proof depends on

- [Convolution of a function with a Fourier character](../../fej-r-kernel-and-fej-r-s-theorem/fourier-integral-convolution.md)
- [The Dirichlet kernel has integral one](../../fej-r-kernel-and-fej-r-s-theorem/integral-dirichlet-sum.md)
- [Riemann–Lebesgue lemma on an interval](../../riemann-lebesgue-lemma/tendsto-fourier-coeff-on-cofinite.md)

## Expansion

Attach the sine quotient formula for the Dirichlet kernel used to split the error into two oscillatory integrals (Kinnunen, §2.8, Lemma 2.45, p. 30; §2.10, Theorem 2.49, pp. 34–35).

## Sources

- Juha Kinnunen, *Partial Differential Equations*, Aalto University, 2025, [§2.10, Theorem 2.49 and proof, pp. 34–35](https://math.aalto.fi/~jkkinnun/files/pde.pdf#page=37).
- Kinnunen, [§2.3, Definition 2.18 and Remark 2.19(1), pp. 15–16](https://math.aalto.fi/~jkkinnun/files/pde.pdf#page=18) (coefficients and symmetric sums); [§2.1, (2.1), p. 7](https://math.aalto.fi/~jkkinnun/files/pde.pdf#page=10) (period convention).
- Kinnunen, [§2.8, (2.44) and Lemma 2.45, pp. 29–30](https://math.aalto.fi/~jkkinnun/files/pde.pdf#page=32) (Dirichlet kernel); [§2.4, Remark 2.34(2), p. 24](https://math.aalto.fi/~jkkinnun/files/pde.pdf#page=27) (coefficient decay in both frequency directions).

## Related topics

- [Dirichlet–Jordan theorem on pointwise convergence of Fourier series](../dirichlet-pointwise-convergence.md)
- [Dirichlet's theorem on pointwise convergence of Fourier series](../dirichlet-pointwise.md)
