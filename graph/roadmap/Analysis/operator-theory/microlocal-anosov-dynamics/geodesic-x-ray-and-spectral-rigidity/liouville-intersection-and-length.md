# Intersection with the Liouville current gives length

Let $(M,g)$ be a closed connected smooth Riemannian surface of strictly negative Gaussian curvature. Write $X$ for its universal cover with the lifted distance $d_g$ and $L_g$ for its Liouville current on unoriented geodesic lines. Use the normalisation $\tfrac12|d\alpha|$ on a transversal representing one direction per line, where $\alpha$ is the canonical Liouville form on the unit tangent bundle of $X$. For distinct $x,y\in X$, let $E_g(x,y)$ consist of lines crossing the geodesic segment $[x,y)$ transversely, including crossings at $x$ but not at $y$.

The mass of this set is the length of the segment:

$$
L_g(E_g(x,y))=d_g(x,y).
$$

For a nontrivial free homotopy class $c$ of loops in $M$, let $[x,y)$ be a lift of one full traversal of its closed geodesic, with the final endpoint omitted. The traversal is the one prescribed by $c$, not necessarily the shortest period of the orbit. The intersection number $i(L_g,c)$, defined as the mass of lines crossing this fundamental segment, equals the marked length $\mathcal L_g(c)$:

$$
i(L_g,c)=L_g(E_g(x,y))=\mathcal L_g(c).
$$

## Expansion

- The crossing coordinates given by arclength on a line and angle in $(0,\pi)$.
- The transverse Liouville density in crossing coordinates.
- The axis of a deck transformation representing a nontrivial free homotopy class.

## Depends on

- [The Liouville current](liouville-current-of-a-surface.md) with one half of the absolute transverse two-form.
- [Marked length spectrum](marked-length-spectrum-and-burns-katok-conjecture.md): the length of the closed geodesic in each class.

## Proof depends on

- [The canonical Liouville form](../anosov-and-contact-flows/canonical-contact-structure-on-unit-tangent-bundle.md) on a unit tangent bundle.
- [Cartan–Hadamard theorem](../../../../Geometry/differential-geometry/differentiable-manifolds/riemannian-geometry/sphere-theorem/comparison-geometry/cartan-hadamard-theorem.md): uniqueness and minimality of segments in the cover.
- [Shortest geodesics in a free homotopy class](../../../../Geometry/differential-geometry/differentiable-manifolds/riemannian-geometry/geodesic-flow/shortest-geodesics-in-a-free-homotopy-class.md): the full traversal of a representative.

## Sources

- J.-P. Otal, *Le spectre marqué des longueurs des surfaces à courbure négative*, Ann. of Math. (2) 131 (1990), no. 1, 151–162, [DOI: 10.2307/1971511](https://doi.org/10.2307/1971511).
