# Testing a finite limit at infinity in the reciprocal coordinate

Let $f$ be complex-valued on $\{z\in\mathbb C:|z|>R_0\}$ for some $R_0>0$. For any finite $b\in\mathbb C$,

$$
\lim_{z\to\infty} f(z)=b
\quad\Longleftrightarrow\quad
\lim_{u\to0} f(1/u)=b.
$$

On the left, for each $\varepsilon>0$ one requires $|f(z)-b|<\varepsilon$ for all sufficiently large $|z|$. On the right, the same tolerance must hold for $f(1/u)$ for all sufficiently small nonzero $|u|$.

## Depends on

- [Open ball in a pseudometric space](../../../../../../Topology/metric-spaces/metric-open-ball.md): the target neighborhoods of the finite limit and the punctured approach to zero.
- [Chart Infty](../../../../../../Geometry/differential-geometry/differentiable-manifolds/complex-geometry/the-riemann-sphere/chart-infty.md): on the nonzero finite plane the reciprocal coordinate is $u=1/z$.

## Proof depends on

- [Chart Infty symm apply](../../../../../../Geometry/differential-geometry/differentiable-manifolds/complex-geometry/the-riemann-sphere/chart-infty-symm-apply.md): the inverse coordinate takes a nonzero $u$ to $1/u$, and zero to infinity.

## Sources

- Juan Carlos Ponce Campuzano, [*Complex Analysis: A Visual and Interactive Introduction*](https://complex-analysis.com/), English web edition, site version released in 2024, read 11 December 2026 (ISBN 978-0-6485736-0-9), chapter 2, [“Riemann Sphere,” subsection “Infinite Limits”](https://complex-analysis.com/content/riemann_sphere.html#section2), second equivalence of the theorem following Examples 1–3.

## Related topics

- [Tendsto inv cocompact](../../../../geometric-function-theory/loewner-equation/properties-of-half-plane-capacity/tendsto-inv-cocompact.md): the special reciprocal function tends to zero at infinity.
