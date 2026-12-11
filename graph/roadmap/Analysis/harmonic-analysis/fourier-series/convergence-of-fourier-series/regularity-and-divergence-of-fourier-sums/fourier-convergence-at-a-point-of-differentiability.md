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
- [Riemann–Lebesgue lemma on an interval](../../riemann-lebesgue-lemma/tendsto-fourier-coeff-on-cofinite.md): after extending the two weights across zero they are integrable on the period. Their sine and cosine integrals are linear combinations of Fourier coefficients at both $N$ and $-N$, which tend to zero.

## Expansion

Attach the Dirichlet kernel sine quotient (Lemma 2.45, p. 30) and the removable-singularity step in Theorem 2.49, pp. 34–35: the difference quotient tends to $-f'(x_0)$ and $t\cot(t/2)$ tends to $2$ as $t\to0$, so the two weights extend continuously on the integration interval.

## Sources

- Juha Kinnunen, *Partial Differential Equations*, Aalto University, 2025, [§2.10, Theorem 2.49 and proof, pp. 34–35](https://math.aalto.fi/~jkkinnun/files/pde.pdf#page=37).
- Kinnunen, [§2.3, Definition 2.18 and Remark 2.19(1), pp. 15–16](https://math.aalto.fi/~jkkinnun/files/pde.pdf#page=18) (coefficients and symmetric sums); [§2.1, (2.1), p. 7](https://math.aalto.fi/~jkkinnun/files/pde.pdf#page=10) (period convention).
- Kinnunen, [§2.8, (2.44) and Lemma 2.45, pp. 29–30](https://math.aalto.fi/~jkkinnun/files/pde.pdf#page=32) (Dirichlet kernel); [§2.4, Remark 2.34(2), p. 24](https://math.aalto.fi/~jkkinnun/files/pde.pdf#page=27) (coefficient decay in both frequency directions).
- For the removable trigonometric factor, [the real limit of sine divided by its argument](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/SpecialFunctions/Trigonometric/Deriv.lean#L412) gives the limit at zero. In ATLAS, the proof of the Dirichlet–Jordan theorem also verifies the cross-multiplied sine identity for the finite kernel sum; this is a private proof step, not a public declaration credit for the present theorem.

## Related topics

- [Dirichlet–Jordan theorem on pointwise convergence of Fourier series](../dirichlet-pointwise-convergence.md)
- [Dirichlet's theorem on pointwise convergence of Fourier series](../dirichlet-pointwise.md)
