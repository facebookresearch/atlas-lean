# A boundary separation bound gives an explicit open disc in the image

Let $f$ be holomorphic on a neighborhood of a closed disc $\overline{\Delta_r(p)}\subset\mathbb C$, $r>0$. Suppose $\delta>0$ and $|f(z)-f(p)|\ge\delta$ for every $z$ on its boundary circle. Then

$$\Delta_\delta(f(p))\subseteq f(\Delta_r(p)).$$

The target disc is open, with the full separation radius $\delta$. Injectivity is not needed.

## Depends on

- [Topological space](../../../../../Topology/topological-spaces/topological-space.md)
- [Circle in the plane](../../../../../Geometry/euclidean-geometry/circles-and-conics/descartes-and-apollonian-packings/apollonian-circle-packings/plane-circle.md)
- [Closed Disc](../../../../potential-theory/uniqueness-and-growth-of-harmonic-functions/amr22-problem7040/closed-disc.md)
- [Fréchet derivative at a point](../../../../calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md)
- [Open unit disc](../../riemann-mapping-theorem/unit-disk.md): write $\Delta_s(a)=a+s\mathbb D$ for an open disc.

## Proof depends on

- [Rouché's theorem on a disc](../../../cauchy-theory/isolated-singularities-laurent-series-and-residues/rouch-s-theorem/rouche-closed-ball.md): for $|w-f(p)|<\delta$, the constant perturbation $f(p)-w$ is strictly smaller on the circle than $f-f(p)$, which has a zero at the center. Thus $f-w$ has a zero in the open source disc.

## Related topics

- [Nonconstant holomorphic functions of modulus one on the unit circle cover the unit disc](../../ball-subset-image-of-norm-eq-one-on-sphe.md): the unit-modulus boundary theorem on main prescribes an absolute modulus instead of separating the boundary from the center value.

## Sources

- Jiří Lebl, [*Guide to Cultivating Complex Analysis: Working the Complex Field*](https://www.jirka.org/ca/ca.pdf), version 1.10 (November 5, 2026), §5.5, proof of Theorem 5.5.1, pp. 144–145, and the explicit bound in the paragraph following the proof on p. 145.
