# Pointwise oscillation from a ball average

For each integer $n\ge 1$ there is a constant $C_n>0$ with the following property. Let $u:\mathbb R^n\to\mathbb R$ be continuously differentiable and let $B=\{y\in\mathbb R^n:|y-a|<r\}$ for $a\in\mathbb R^n$ and $r>0$. Write $u_B=|B|^{-1}\int_B u(y)\,dy$, using Lebesgue measure. For each $z\in B$,

$$
|u(z)-u_B|\le C_n\int_{B\setminus\{z\}}\frac{|\nabla u(y)|}{|z-y|^{n-1}}\,dy.
$$

The lengths in the integrand are Euclidean, and $\nabla u$ is the classical gradient.

## Depends on

- [Euclidean space $\mathbb{R}^n$](../../../function-spaces/sobolev-embedding-theorem/e.md)
- [Open ball in a pseudometric space](../../../../Topology/metric-spaces/metric-open-ball.md)
- [Euclidean Volume](../../../../Geometry/convex-geometry/convex-bodies/symmetric-mahler-volume-bound/euclidean-volume.md)

## Proof depends on

None.

## Sources

- Juha Kinnunen, Sobolev Spaces, Department of Mathematics, Aalto University (2026), §5.3, Lemma 5.22, pp. 133–134. https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=136
