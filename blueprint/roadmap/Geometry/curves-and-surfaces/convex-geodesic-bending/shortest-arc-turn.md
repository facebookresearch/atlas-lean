# What a universal bound for shortest arcs controls

On a smooth surface the ambient turn of a unit-speed arc is the length of its **unit tangent** path on the sphere. The surface **normal** traces a different path there. On a convex polyhedron one can see the distinction at an edge: the forward direction of travel changes, and the two face normals also make an angle, not in general the same angle. Both measurements count the traversal, not just its image as a set.

## Expansion

- There is a finite absolute constant $C$ such that on the boundary of **any closed convex set with nonempty interior in** $\mathbb R^3$, every path minimising boundary length between two given points has ambient turn at most $C$ (Lebedeva–Petrunin). For a nonsmooth arc the turn is the supremum of the sums of successive direction changes of inscribed open polygons in traversal order. Neither smoothness nor a prescribed inner-to-outer radius ratio is required. This is a cited theorem, not the limit of a concentric-ball estimate as the inner radius vanishes.
- The universal constant cannot be $2\pi$: Bárány, Kuperberg and Zamfirescu construct a convex polyhedron and two boundary points whose **unique** shortest boundary path has turn strictly greater than $2\pi$. The turn here sums angles at interior joints; no closing chord or angle at an endpoint is included.
- A uniform bound on tangent turn does not bound the travel of the normal. In the polyhedral formulation, join the successive outward normals of the faces visited across edges by shorter great-circle arcs. For each $M>0$ there is a convex polytope in three-space and a shortest boundary path for which the sum of these normal angles exceeds $M$. This is a family of finite examples, not a claim that a smooth compact geodesic arc on one smooth surface has a nonrectifiable normal trace.
- Even an upper bound on length by the intrinsic diameter does not let one replace a minimiser by an arbitrary geodesic. On the ellipsoid $x^2+y^2+z^2/A^2=1$ with $A>1$, the unit equator is a geodesic: its unit-speed acceleration is inward normal. Follow it for $2\pi n+1$ units to a point also reachable by an arc of length $1$. Its turn is $2\pi n+1$, yet the distance between the poles is at least their chord $2A$. Taking $2A>2\pi n+1$ gives arbitrarily large turn with length below the diameter and with distinct endpoints.

## Depends on

- [A convex body in Euclidean space](../../convex-geometry/hyperplane-slicing-problem/is-convex-body.md) (compactness is needed for the polytopes, not for the universal theorem)
- [Length of the unit tangent from its speed](../../../Analysis/real-functions/multivariable-calculus/length-of-a-curve/curve-length-eq-integral-norm-deriv.md)
- [A distance-realising segment in a metric space](../../metric-geometry/geodesics-in-metric-spaces/is-geodesic-segment.md) (use boundary distance, not chord distance)

## Sources

- N. Lebedeva and A. Petrunin, [*On the total curvature of minimizing geodesics on convex surfaces*, arXiv:1511.07911v3](https://arxiv.org/pdf/1511.07911v3), Theorem 1.1 and §§1–2, pp. 1–3 (universal estimate, curve turn and meaning of convex surface); §12, p. 17 (why even a diameter restriction cannot replace minimality). The equator calculation illustrates the latter distinction.
- I. Bárány, K. Kuperberg and T. Zamfirescu, [*Total curvature and spiralling shortest paths*, arXiv:math/0301338](https://arxiv.org/pdf/math/0301338), §3, Theorem 2, p. 6 (unique shortest path exceeding a full turn), and §4, Remark 3, p. 8 (unbounded sum of face-normal angles, including the example credited to J. Pach). That sum is not the spiralling number about the chord studied in their Theorem 3.
- A. Petrunin and S. Zamora Barrera, [*What is differential geometry?: curves and surfaces*, v7](https://arxiv.org/pdf/2012.11814v7), Exercise 15.23, p. 131 and remark following Exercise 15.28, p. 133 (the one-sided comparison with the normal path and the stronger assertion it does not give).
