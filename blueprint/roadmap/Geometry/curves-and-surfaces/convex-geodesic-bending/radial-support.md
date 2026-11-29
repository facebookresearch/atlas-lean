# Bounding turn by distance from an interior point

Let $c:[0,\ell]\to\partial K$ be a unit-speed geodesic on the smooth boundary of a convex body in Euclidean three-space. Put $k=|c''|$ and let $N$ be the outward unit normal along $c$. Its acceleration is $-kN$: it is normal, and the tangent plane supports the body, so a boundary curve bends towards the inner half-space or has zero normal acceleration. No strict convexity is needed. The distance calculation below holds for every such geodesic; only the last length comparison needs a shortest arc.

## Expansion

- For an interior point $p$, write $h_p=\langle c-p,N\rangle$ for the distance from $p$ to the supporting tangent plane and $q=|c-p|^2$. Then $q''=2-2kh_p\le2$. This concerns squared **Euclidean** distance to $p$, not intrinsic distance along the boundary.
- Suppose $\overline B(0,\varepsilon)\subset K\subset\overline B(0,1)$, with $0<\varepsilon\le1$. Testing the supporting plane against $\varepsilon N$ yields $h_0\ge\varepsilon$. In particular the cosine of the angle between the outward normal and the position vector is $h_0/|c|\ge\varepsilon$. Also $|q'|=2|\langle c,c'\rangle|\le2$ for $p=0$.
- On any such arc, $\int_0^\ell k h_0\,ds=\ell-\tfrac12(q'(\ell)-q'(0))$. Hence $\varepsilon\Phi(c)\le\ell+2$, where $\Phi(c)=\int_0^\ell k\,ds$ on this interval, not the [integral over a fixed period](../f-ry-milnor-theorem/total-curvature.md) used for a periodic knot. Keeping the support distance intact saves a factor of $\varepsilon$ over bounding $|c|$ and the cosine separately.
- If $c$ realises the intrinsic distance **between its own endpoints**, then $\Phi(c)\le(\pi+2)/\varepsilon$, in particular $\Phi(c)\le100/\varepsilon^2$. For the length input, lift each endpoint to the enclosing unit sphere along its outward supporting ray. Nearest-point projection onto $K$ takes the shorter spherical arc between the lifts (either semicircle for antipodes) to a boundary competitor of length at most $\pi$. Minimality gives $\ell\le\pi$. The endpoints need not be a farthest pair, and neither curvature constant is asserted to be optimal.

## Depends on

- [Convex bodies](../../convex-geometry/hyperplane-slicing-problem/is-convex-body.md)
- [Curvature of a space curve](../f-ry-milnor-theorem/curvature.md)
- [Boundary distance realised along a whole segment](../../metric-geometry/geodesics-in-metric-spaces/is-geodesic-segment.md) (needed only for the shortest-arc bound)
- [Local geodesics at fixed speed](../../metric-geometry/geodesics-in-metric-spaces/is-geodesic-on-with-speed.md) (for the boundary length metric)

## Proof depends on

- [Nearest-point projection is nonexpansive](../../../Analysis/hilbert-spaces/hilbert-projection-theorem/lipschitz-with-convex-projection.md)
- [The supporting inequality for a projection](../../../Analysis/hilbert-spaces/hilbert-projection-theorem/convex-projection-variational.md)

## Sources

- A. Petrunin and S. Zamora Barrera, [*What is differential geometry?: curves and surfaces*, v7](https://arxiv.org/pdf/2012.11814v7), Exercise 15.22, p. 131, Theorem 15.27 and Exercise 15.28(a–e), pp. 132–133; semisolutions pp. 201–202. The exercise asks for $100/\varepsilon^2$; the estimate with one inverse power is obtained above from the supporting-plane inequality in hint (a).
- F. Paulin, [*Introduction topologique à la géométrie*, M1, 2025–26](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_GeometrieM1Orsay.pdf), Theorem 8.16, pp. 346–350 (normal acceleration for arclength motion that is locally shortest), and Proposition 8.20, p. 351 (great circles). These supply the geodesic background, not the convex-body estimate.
