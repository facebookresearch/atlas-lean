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

## Depends on

- [The Liouville current](liouville-current-of-a-surface.md) with one half of the absolute transverse two-form.
- [The canonical Liouville form](../anosov-and-contact-flows/canonical-contact-structure-on-unit-tangent-bundle.md) on a unit tangent bundle.
- [Marked length spectrum](marked-length-spectrum-and-burns-katok-conjecture.md): the length of the closed geodesic in each class.

## Proof depends on

- [Cartan–Hadamard theorem](../../../../Geometry/differential-geometry/differentiable-manifolds/riemannian-geometry/sphere-theorem/comparison-geometry/cartan-hadamard-theorem.md): the segment from $x$ to $y$ lies on a unique line.
- [Crossing coordinates for the transverse Liouville density](../anosov-and-contact-flows/liouville-crossing-coordinates.md), with one direction per unoriented line.
- [Product integral as an iterated integral](../../../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/product-integral-as-an-iterated-integral.md) and [integration of a derivative on an ordered interval](../../../real-functions/integration/integral-of-a-derivative-on-an-ordered-interval.md), for the angular factor.
- [A closed geodesic lifts to an axis of its deck transformation](../../../../Geometry/differential-geometry/differentiable-manifolds/riemannian-geometry/geodesic-flow/deck-axis-of-a-closed-geodesic.md), for the entire marked traversal.

## Sources

- J.-P. Otal, *Le spectre marqué des longueurs des surfaces à courbure négative*, Ann. of Math. (2) 131 (1990), no. 1, 151–162, [DOI: 10.2307/1971511](https://doi.org/10.2307/1971511).
