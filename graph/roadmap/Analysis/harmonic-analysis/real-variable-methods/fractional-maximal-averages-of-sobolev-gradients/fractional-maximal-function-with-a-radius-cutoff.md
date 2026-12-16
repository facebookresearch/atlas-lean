# Fractional maximal function with a radius cutoff

Let $n\ge1$, $0\le\alpha<n$ and $0<R\le\infty$. For a real $f\in L^1_{\mathrm{loc}}(\mathbb R^n)$ (Lebesgue measurable and integrable on each bounded ball), define

$$
M_{\alpha,R}f(x)=\sup_{0<r<R}\frac{r^\alpha}{|B(x,r)|}\int_{B(x,r)}|f(z)|\,dz.
$$

The balls are open Euclidean balls centered at $x$, and $|B(x,r)|$ is their Lebesgue volume. The supremum may be infinite. Write $M_\alpha=M_{\alpha,\infty}$ for the operator over all positive radii. In particular $M_0$ is the centered Hardy–Littlewood maximal function. The integrand is the magnitude of $f$ itself, with no ball mean subtracted.

## Depends on

- [Euclidean space $\mathbb{R}^n$](../../../function-spaces/sobolev-embedding-theorem/e.md)
- [Open ball in a pseudometric space](../../../../Topology/metric-spaces/metric-open-ball.md)
- [Euclidean Volume](../../../../Geometry/convex-geometry/convex-bodies/symmetric-mahler-volume-bound/euclidean-volume.md)
- [Measurable function](../../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/measurable-functions/measurable.md)
- [Spatial mean](../../../function-spaces/sobolev-classes-on-space-time-cylinders/spatial-mean.md): take the Lebesgue mean of $|f|$ on each positive-radius ball before multiplying by $r^\alpha$.

## Sources

- Juha Kinnunen, *Sobolev Spaces* (Aalto University, 2026), [§5.5, Definition 5.51, p. 150](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=153).
