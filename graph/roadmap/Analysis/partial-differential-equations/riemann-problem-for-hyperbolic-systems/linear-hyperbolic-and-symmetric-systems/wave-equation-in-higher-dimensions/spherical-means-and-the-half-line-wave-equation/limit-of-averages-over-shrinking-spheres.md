# Limit of averages over shrinking spheres

Let $n\ge 2$ and let $f:\mathbb R^n\to\mathbb R$ be continuous. Fix $x\in\mathbb R^n$. For $r>0$, let $S_r(x)=\partial B(x,r)$ be the sphere of radius $r$ about $x$, with surface measure $dS$ and total area $|S_r(x)|$. Then

$$
\lim_{r\downarrow 0}\frac{1}{|S_r(x)|}\int_{S_r(x)} f(y)\,dS(y)=f(x).
$$

## Depends on

- [Spherical mean](../spherical-mean.md)
- [Continuous map between topological spaces](../../../../../../Topology/topological-spaces/continuous-map.md)
- [Open ball in a pseudometric space](../../../../../../Topology/metric-spaces/metric-open-ball.md)
- [Surface measure on the boundary](../../../../../../Biology/biophysics/weak-cahn-hilliard-darcy-tumour-models/surface-measure.md)
- [Bochner integral](../../../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md)

## Proof depends on

- [Integral of a constant](../../../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral-const.md)
- [Norm of an integral](../../../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/norm-integral-le-integral-norm.md)
- [Monotonicity of the integral of integrable functions](../../../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral-mono.md)

## Expansion

Attach the positive, finite surface area of a sphere of positive radius used in the normalization (Kinnunen, §4.5, Remark 4.23, p. 116).

## Sources

- Juha Kinnunen, *Partial Differential Equations*, Aalto University, 2025, [§6.3, (6.12), p. 175](https://math.aalto.fi/~jkkinnun/files/pde.pdf#page=178) (the shrinking-radius limit for a continuous spatial function).
- Kinnunen, [§4.5, proof of Theorem 4.19, Step 6, p. 115](https://math.aalto.fi/~jkkinnun/files/pde.pdf#page=118) (estimate of the difference from the value at the centre); [Remark 4.23, p. 116](https://math.aalto.fi/~jkkinnun/files/pde.pdf#page=119) (surface area).
