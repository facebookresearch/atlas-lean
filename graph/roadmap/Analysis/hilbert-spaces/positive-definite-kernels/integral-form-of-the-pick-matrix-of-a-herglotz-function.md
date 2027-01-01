# The Pick matrix of $a+bz+\int(\frac1{t-z}-\frac t{1+t^2})\,d\mu(t)$ is $b+\int\frac{d\mu(t)}{(t-z_j)(t-\overline{z_k})}$

Let $a\in\mathbb R$, $b\ge0$ and let $\mu$ be a positive Borel measure on $\mathbb R$ with $\int(1+t^2)^{-1}\,d\mu(t)<\infty$. For $z$ and $w$ in the upper half-plane, the functions $t\mapsto\frac1{t-z}-\frac t{1+t^2}$ and $t\mapsto\frac1{(t-z)(t-\overline w)}$ are $\mu$-integrable, so

$$F(z)=a+bz+\int_{\mathbb R}\Bigl(\frac1{t-z}-\frac t{1+t^2}\Bigr)d\mu(t)$$

is defined, and

$$\frac{F(z)-\overline{F(w)}}{z-\overline w}=b+\int_{\mathbb R}\frac{d\mu(t)}{(t-z)(t-\overline w)} .$$

Consequently, for nodes $z_1,\dots,z_N$ in the upper half-plane and $c\in\mathbb C^N$, the Pick matrix $P_{jk}=\frac{F(z_j)-\overline{F(z_k)}}{z_j-\overline{z_k}}$ satisfies

$$\sum_{j,k}\overline{c_j}\,P_{jk}\,c_k=b\,\Bigl|\sum_kc_k\Bigr|^2+\int_{\mathbb R}\Bigl|\sum_k\frac{c_k}{t-\overline{z_k}}\Bigr|^2d\mu(t)\ \ge0 .$$

## Depends on

- [Measure](../../../MeasureTheory/measures/measures-and-countable-additivity/measures/measure.md)
- [Bochner integral](../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md)
- [Upper Half Plane](../../../AlgebraicGeometry/hodge-theory/limiting-hodge-structures/upper-half-plane.md)

## Proof depends on

- [Passing a continuous linear map through a Bochner integral](../../../MeasureTheory/integration/bochner-integration-and-integrability/continuous-linear-maps-commute-with-integration/passing-a-continuous-linear-map-through-a-bochne.md): commuting integration with real-linear complex conjugation.
- [Monotonicity of the integral](../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/lintegral-mono.md): for the domination by multiples of $(1+t^2)^{-1}$.
- [Continuous maps on a compact space are bounded](../../../Topology/function-spaces/continuous-functions-on-compact-spaces/continuous-maps-on-a-compact-space-are-bounded.md): for the weight ratios on a compact interval between the two tails.
- [Almost everywhere strong measurability on a measurable set of continuity](../../../MeasureTheory/measurable-spaces/strongly-measurable-functions/ae-strong-measurability-on-a-set-of-continuity.md): for the continuous integrands.

## Expansion

- Formalize the integral form of the Pick matrix of a Herglotz function.

## Sources

- The result is derived here.
