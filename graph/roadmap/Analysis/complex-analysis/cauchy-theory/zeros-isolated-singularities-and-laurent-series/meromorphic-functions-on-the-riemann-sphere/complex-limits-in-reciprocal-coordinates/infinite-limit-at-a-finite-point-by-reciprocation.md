# Testing an infinite limit at a finite point by reciprocation

Let $a\in\mathbb C$, and let $f$ be complex-valued on a punctured disc about $a$. Then

$$
\lim_{z\to a} f(z)=\infty
\quad\Longleftrightarrow\quad
\lim_{z\to a}\frac{1}{f(z)}=0.
$$

Both approaches omit $a$. The left side means that, given $M>0$, some $\delta>0$ makes $|f(z)|>M$ throughout $0<|z-a|<\delta$. In a reciprocal of a function value, use $1/0=\infty$ on the extended plane. For that reciprocal to tend to zero, each open disc about zero must contain all its values sufficiently far along the indicated approach; the point $\infty$ belongs to none of these discs.

## Depends on

- [Open ball in a pseudometric space](../../../../../../Topology/metric-spaces/metric-open-ball.md): the punctured source disc and the target discs about zero.
- [Inv](../../../../../../Geometry/differential-geometry/differentiable-manifolds/complex-geometry/the-riemann-sphere/inv.md): the reciprocal of a zero value is the point at infinity.

## Proof depends on

- [Cont MDiff inv](../../../../../../Geometry/differential-geometry/differentiable-manifolds/complex-geometry/the-riemann-sphere/cont-mdiff-inv.md): sphere inversion is continuous at both ends of the exchange between zero and infinity.
- [Tendsto cocompact iff norm](../../../../geometric-function-theory/loewner-equation/properties-of-half-plane-capacity/tendsto-cocompact-iff-norm.md): tending to complex infinity means escape beyond every norm bound.

## Sources

- Juan Carlos Ponce Campuzano, [*Complex Analysis: A Visual and Interactive Introduction*](https://complex-analysis.com/), English web edition, site version released in 2024, read 11 December 2026 (ISBN 978-0-6485736-0-9), chapter 2, [“Riemann Sphere,” subsection “Infinite Limits”](https://complex-analysis.com/content/riemann_sphere.html#section2), first equivalence of the theorem following Examples 1–3.
- The same text and version, chapter 2, [“Riemann Sphere,” subsection “The Point at infinity”](https://complex-analysis.com/content/riemann_sphere.html#section1), for division by zero on the extended plane.
