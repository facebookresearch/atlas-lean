# Periodic interval kernels and arc averages

For $0<\varepsilon<1$, define $K_\varepsilon$ on $[-\pi,\pi)$ by

$$
 K_\varepsilon(t)=\varepsilon^{-1}\mathbf 1_{[-\pi\varepsilon,\pi\varepsilon]}(t),
$$

and extend it with period $2\pi$. Its normalized integral is one, and for each fixed $\delta>0$ its absolute mass on $\delta<|t|\le\pi$ vanishes for all sufficiently small $\varepsilon$.

Let $f$ be $2\pi$-periodic and integrable over a period. For each $x$, normalized circle convolution gives the average on the arc of length $2\pi\varepsilon$ centered at $x$:

$$
 \frac1{2\pi}\int_{-\pi}^{\pi} f(x-t)K_\varepsilon(t)\,dt
 =\frac1{2\pi\varepsilon}\int_{x-\pi\varepsilon}^{x+\pi\varepsilon}f(s)\,ds.
$$

The right side uses the periodic extension when the interval crosses an endpoint of the chosen period. At every continuity point $x$ of the chosen representative, these averages tend to $f(x)$ as $\varepsilon\downarrow0$.

## Depends on

- [The circle $\mathbb{R}/2\pi\mathbb{Z}$](../t.md)
- [Good kernel family on the circle](good-kernel-family-on-the-circle.md)
- [Indicator function of a set](../../../../../../Algebra/algebraic-identities/indicator-one.md)
- [The space $L^p$ of a measure](../../../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)
- [Oriented interval integral](../../../../../../MeasureTheory/integration/interval-circle-and-periodic-integrals/oriented-interval-integral.md)
- [Continuous map between topological spaces](../../../../../../Topology/topological-spaces/continuous-map.md)

## Proof depends on

- [Change of variables on an injective differentiable image](../../../../../real-functions/multivariable-calculus/integration-in-several-variables/change-of-variables-on-an-injective-differentiable-image.md): restricting the convolution integral to the support of the kernel and setting $s=x-t$ gives the displayed interval.
- [Norm of an integral](../../../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/norm-integral-le-integral-norm.md): at a continuity point, subtracting $f(x)$ bounds the absolute error by the maximum allowed oscillation on the shrinking interval.

## Sources

- Juha Kinnunen, *Partial Differential Equations*, Aalto University, 2025, [§2.14, Example 2.75, pp. 63–64](https://math.aalto.fi/~jkkinnun/files/pde.pdf#page=66), especially [the change of variables and limit, p. 64](https://math.aalto.fi/~jkkinnun/files/pde.pdf#page=67); [Definition 2.72, p. 61](https://math.aalto.fi/~jkkinnun/files/pde.pdf#page=64) fixes the circle normalization.
