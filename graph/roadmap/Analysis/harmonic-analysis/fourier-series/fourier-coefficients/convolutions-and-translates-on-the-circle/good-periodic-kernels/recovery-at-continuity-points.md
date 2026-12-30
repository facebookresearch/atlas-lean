# Recovery by good periodic kernels at continuity points

Let $f:\mathbb R\to\mathbb C$ be bounded, measurable and $2\pi$-periodic, and let $(K_\varepsilon)_{\varepsilon>0}$ be a good kernel family on the circle. Use normalized convolution

$$
 (f*K_\varepsilon)(x)=\frac1{2\pi}\int_{-\pi}^{\pi}f(x-t)K_\varepsilon(t)\,dt.
$$

At each $x$ where $f$ is continuous, $(f*K_\varepsilon)(x)\to f(x)$ as $\varepsilon\downarrow0$, even if $f$ is discontinuous elsewhere. If $f$ is continuous on the entire circle, then

$$
 \lim_{\varepsilon\downarrow0}\sup_{-\pi\le x\le\pi}|(f*K_\varepsilon)(x)-f(x)|=0.
$$

## Depends on

- [Good kernel family on the circle](good-kernel-family-on-the-circle.md)
- [The circle $\mathbb{R}/2\pi\mathbb{Z}$](../t.md)
- [Oriented interval integral](../../../../../../MeasureTheory/integration/interval-circle-and-periodic-integrals/oriented-interval-integral.md)
- [Measurable function](../../../../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/measurable-functions/measurable.md)
- [Continuous map between topological spaces](../../../../../../Topology/topological-spaces/continuous-map.md)

## Proof depends on

- [Norm of an integral](../../../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/norm-integral-le-integral-norm.md): after subtracting the constant using the unit mass, the error is bounded by the integral of the absolute translation difference against the absolute kernel.
- [Uniform continuity of a function on a subset](../../../../../../Topology/uniform-spaces/uniform-continuity-real.md): a uniform continuity radius gives the same near-zero error bound for all evaluation points.
- [Uniform continuity of continuous functions on the circle](uniform-continuity-on-the-circle.md)
- [Heine–Cantor theorem: continuity on a compact uniform space implies uniform continuity](../../../../../../Topology/uniform-spaces/the-heine-cantor-theorem/continuity-on-a-compact-uniform-space-implies-un.md) (for the uniform conclusion).

## Sources

- Juha Kinnunen, *Partial Differential Equations*, Aalto University, 2025, [§2.14, Theorem 2.74, pp. 62–63](https://math.aalto.fi/~jkkinnun/files/pde.pdf#page=65) (pointwise and uniform conclusions and proof); [§2.9, p. 32](https://math.aalto.fi/~jkkinnun/files/pde.pdf#page=35) (circle convolution normalization).

## Related topics

- [Fejér's theorem: uniform convergence of Cesàro–Fourier means](../../../summability-kernels/fej-r-kernel-and-fej-r-s-theorem/fejer-uniform-convergence.md)
