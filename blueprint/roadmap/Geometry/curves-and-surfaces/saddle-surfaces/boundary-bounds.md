# How the boundary constrains a saddle surface

A compact saddle surface cannot bulge past a closed half-space containing its boundary. For a disc whose boundary lies on a sphere centred on the disc, this restriction also puts a lower bound on how much boundary and area are needed.

## Expansion

- If the boundary of a compact smooth saddle surface lies in a closed convex set in three-space, the whole surface lies there. In particular it lies in the convex hull of its boundary: that hull is closed because the boundary is compact.
- Let a compact smooth saddle disc contain $p$ and have its boundary on the Euclidean sphere of radius one centred at $p$. Its single boundary loop cannot fit into an open hemisphere about $p$, since then its convex hull would miss $p$. The hemisphere lemma for closed spherical curves gives boundary length at least $2\pi$.
- Under the same hypotheses the disc has area at least $\pi$. The flat unit disc attains both bounds.
- The length bound is false without the disc hypothesis. Intersect a thin round cylinder with the closed unit ball centred at a point on its waist circle. For sufficiently small cylinder radius this cuts out an annulus with two boundary loops on the sphere, whose total length tends to zero with the cylinder radius.
- A nonempty properly embedded, noncompact smooth saddle surface without boundary cannot lie in a solid circular cone with one nappe and half-angle strictly less than $\pi/2$. A transverse plane across the cone would cut off a compact piece on the vertex side with all its boundary in that plane.

For the area bound, cut at a regular value $0<r<1$ of distance from $p$. The sublevel component containing $p$ is a disc: an inner boundary loop would enclose a hole in the original disc, with distance greater than $r$ just inside the hole. At an interior maximum there the sheet would touch a containing sphere from within, forcing positive Gaussian curvature. The length bound scaled to radius $r$ now gives at least $2\pi r$ on this level alone. Coarea for distance, whose tangential gradient has norm at most one away from $p$, bounds the area below by the integral of the level lengths. Integrating from zero to one gives $\pi$.

## Depends on

- [The smooth saddle condition](asymptotic-directions.md)
- [Compactness of a finite-dimensional convex hull](../../convex-geometry/straszewicz-s-theorem/convex-hull-of-compact.md)
- [Length of a smooth Euclidean arc](../../../Analysis/real-functions/multivariable-calculus/length-of-a-curve/curve-length-eq-integral-norm-deriv.md)
- [Riemannian volume, in dimension two](../../riemannian-geometry/riemannian-volume/riemannian-volume.md)

## Proof depends on

- [Regular values of the radial function away from its centre](../../differential-topology/sard-s-theorem/sard-euclidean-open.md)

## Sources

- A. Petrunin and S. Zamora Barrera, [*What is differential geometry?*, v7](https://arxiv.org/pdf/2012.11814v7), §13B, lemma 13.6, exercise 13.8 and its coarea remark, and exercise 13.9, pp. 111–112; hints p. 199. The boundary length uses the hemisphere lemma 2.23, pp. 25–26. For the meaning of an open surface here, see §8D, pp. 77–78.
