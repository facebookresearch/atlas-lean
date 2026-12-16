# Testing an infinite limit at infinity by reciprocation

Let $f$ be complex-valued on $\{z\in\mathbb C:|z|>R_0\}$ for some $R_0>0$. Then

$$
\lim_{z\to\infty}f(z)=\infty
\quad\Longleftrightarrow\quad
\lim_{u\to0}\frac{1}{f(1/u)}=0.
$$

The left side requires $|f(z)|>M$ for all sufficiently large $|z|$, for every $M>0$. The approach to zero on the right uses only $u\ne0$. In a reciprocal of a function value, use $1/0=\infty$ on the extended plane. For that reciprocal to tend to zero, each open disc about zero must contain all its values sufficiently far along the indicated approach; the point $\infty$ belongs to none of these discs.

## Depends on

- [Open ball in a pseudometric space](../../../../../../Topology/metric-spaces/metric-open-ball.md): the punctured discs in the source and the discs about the limit zero.
- [Inv](../../../../../../Geometry/differential-geometry/differentiable-manifolds/complex-geometry/the-riemann-sphere/inv.md): reciprocation of the function values uses the extended-plane convention.

## Proof depends on

- [Testing an infinite limit at a finite point by reciprocation](infinite-limit-at-a-finite-point-by-reciprocation.md): apply the finite-point criterion at zero to the function of the reciprocal variable.
- [Chart Infty](../../../../../../Geometry/differential-geometry/differentiable-manifolds/complex-geometry/the-riemann-sphere/chart-infty.md): approaching the source point at infinity in this chart means that the nonzero reciprocal variable approaches zero.

## Sources

- Juan Carlos Ponce Campuzano, [*Complex Analysis: A Visual and Interactive Introduction*](https://complex-analysis.com/), English web edition, site version released in 2024, read 11 December 2026 (ISBN 978-0-6485736-0-9), chapter 2, [“Riemann Sphere,” subsection “Infinite Limits”](https://complex-analysis.com/content/riemann_sphere.html#section2), third equivalence of the theorem following Examples 1–3.
- The same text and version, chapter 2, [“Riemann Sphere,” subsection “The Point at infinity”](https://complex-analysis.com/content/riemann_sphere.html#section1), for division by zero on the extended plane.
