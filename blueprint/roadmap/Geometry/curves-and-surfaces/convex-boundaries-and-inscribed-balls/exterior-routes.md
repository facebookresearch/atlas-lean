# Comparing exterior routes with travel along the boundary

Let $C$ be a closed convex solid in Euclidean three-space with connected smooth boundary $\Sigma$. Two points $p,q$ of $\Sigma$ have a Euclidean chord distance $|p-q|$ and a boundary distance $d_\Sigma(p,q)$, the infimum of lengths of paths that stay on $\Sigma$. A path that stays outside the *interior* of $C$ need not itself lie on $\Sigma$.

## Expansion

- The nearest-point projection to $C$ fixes $\Sigma$. It sends every exterior point to $\Sigma$, not to an interior point of $C$. Its $1$-Lipschitz bound therefore compares an entire exterior traversal, counted with multiplicity, to a path on the boundary with the same endpoints.
- Any rectifiable path from $p$ to $q$ in $\mathbb R^3\setminus\operatorname{int} C$ has length at least $d_\Sigma(p,q)$, and strictly greater length if it leaves $\Sigma$. For strictness, separate an exterior point of the path from $C$ by a plane and shorten a detour across the plane before projecting. Nonexpansiveness alone is a weak inequality; it does not make every projected subarc strictly shorter.
- On a connected proper smooth boundaryless surface with $K>0$, and for a continuous choice $N$ of unit normal, the comparison with the two supporting planes gives $|N(p)+N(q)|\,d_\Sigma(p,q)\leq 2|p-q|$. Opposite normals give no upper bound by division. The product formulation includes this case.
- Suppose a plane cuts off a **surface disc** $D$ from a compact smooth convex boundary. If reflection across that plane carries the relative interior of $D$ strictly into the solid’s interior, every shortest boundary path joining points of $D$ stays in $D$. The disc is not assumed to be a planar region, and reflecting it merely onto the boundary is a different condition.
- If a compact smooth boundary of positive Gaussian curvature lies in a ball of radius $R$, its intrinsic diameter is at most $\pi R$ and its area is at most $4\pi R^2$. Nearest-point projection from the enclosing sphere reaches the whole boundary: an outward supporting ray at each point meets that sphere. Compare projected spherical arcs for length and use the area contraction of a short map for the area estimate. This projection is not the normal map used to compute total curvature.
- For a unit-speed **minimising** arc $\gamma:[0,L]\to\Sigma$ on a compact smooth strictly convex boundary, the segment from $\gamma(s)-s\gamma'(s)$ to $\gamma(L)$ meets $\Sigma$ somewhere other than $\gamma(L)$ for $0<s<L$. This can fail for a nonminimising geodesic: on a unit great circle take $\gamma(s)=(1,0,0)$, $\gamma'(s)=(0,1,0)$ at $s=2$, then continue for $3\pi/2$ to $(0,-1,0)$. The point $(1,-2,0)$ lies strictly in the outer open half-space of the tangent plane at $(0,-1,0)$, so the segment meets the sphere only at that endpoint.
- A separate rigidity test does not assume convexity: if on a compact connected smooth embedded boundaryless surface the intrinsic distance of **every** pair is a function only of its Euclidean chord length, the surface is a round sphere. On a sphere of radius $R$, that function on the realised chords is $c\mapsto2R\arcsin(c/(2R))$. Equality of the two distances, or a length formula for just one class of curves, is not the hypothesis.

## Depends on

- [The convex side of a positively curved surface](convex-side.md)
- [The nearest point in a closed convex set](../../../Analysis/hilbert-spaces/hilbert-projection-theorem/convex-projection.md)
- [Why this projection is short](../../../Analysis/hilbert-spaces/hilbert-projection-theorem/lipschitz-with-convex-projection.md)
- [The variational inequality that gives its supporting plane](../../../Analysis/hilbert-spaces/hilbert-projection-theorem/convex-projection-variational.md)
- [Length of a differentiable traversal from its speed](../../../Analysis/real-functions/multivariable-calculus/length-of-a-curve/curve-length-eq-integral-norm-deriv.md)
- [The metric measure defining induced area](../../riemannian-geometry/riemannian-volume/riemannian-volume.md)

## Sources

- [Petrunin and Zamora Barrera, *What is differential geometry?: curves and surfaces*, v7](https://arxiv.org/pdf/2012.11814v7), §§14C–D, Lemma 14.3, Theorem 14.4 and Exercises 14.5–14.7, pp.120–122. Theorem 14.4 proves the strict detour comparison. Exercise 15.17 concerns involute visibility; Exercise 15.18 gives the separate all-pairs sphere criterion (p.130; semisolutions pp.200–201).
- Anton Petrunin, *PIGTIKAL (Puzzles in Geometry That I Know and Love)*, second printing (2025), ch. 2, [“Involute of geodesic,” printed p.22 (PDF p.24)](https://amathr.org/wp-content/uploads/2025/01/Petrunin_AMRResMonograghs2Ed2Pr.pdf#page=24) and [its semisolution, printed p.25 (PDF p.27)](https://amathr.org/wp-content/uploads/2025/01/Petrunin_AMRResMonograghs2Ed2Pr.pdf#page=27). For the minimising geodesic, the semisolution shows that the tangent segment followed by the remaining arc is shortest in the closed exterior, ruling out visibility of the endpoint.
- [Frédéric Paulin, *Topologie, analyse et calcul différentiel*](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_analyseI.pdf), Theorem 6.32, pp.203–204. The theorem supplies the projection and its Lipschitz and variational properties in a Hilbert space; the strict detour and the convex-surface conclusions require additional geometry.
