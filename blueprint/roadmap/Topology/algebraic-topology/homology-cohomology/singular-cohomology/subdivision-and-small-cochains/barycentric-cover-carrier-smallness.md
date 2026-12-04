# Subdivision carrier numbers with a face bound

Let $X$ be a topological space and $\mathcal U=(U_i)$ a family of subsets whose interiors cover $X$. For a singular simplex $\sigma:\Delta^n\to X$, let $m(\sigma)$ be the least nonnegative integer such that every closed geometric simplex of the $m(\sigma)$-fold barycentric subdivision of $\Delta^n$ has its $\sigma$-image in some $U_i$. These integers exist. For $n\geq1$ and $0\leq j\leq n$, the face inclusion $\delta_j:\Delta^{n-1}\to\Delta^n$ satisfies $m(\sigma\circ\delta_j)\leq m(\sigma)$. If $\sigma(\Delta^n)\subseteq U_i$ for some $i$, then $m(\sigma)=0$.

## Proof sketch

The diameter of the convex hull of finitely many vertices is their largest pairwise distance: expanding two convex combinations and applying the triangle inequality proves the upper bound, and the vertices give the lower bound. Comparing the full barycenter with a vertex and inducting on proper faces bounds each subdivided simplex's diameter by $q_n=n/(n+1)$ times the original diameter. The case $n=0$ is a point. Iterate this estimate and apply the compact-domain geometric-decay cover theorem to $\sigma$ and the open cover $(\operatorname{int}U_i)$. The finite-coordinate weights embedding and the universe-lift homeomorphism give exactly the standard simplex's topology and affine face maps. A sufficiently fine subdivision is therefore subordinate. Choose the least count for this geometric condition with the original $U_i$; algebraic cancellation in a signed chain does not affect the condition. Barycentric subdivision restricts to the same subdivision on every face, so each face has a sufficient count no larger than $m(\sigma)$. The last assertion is the zero-step condition.

## Depends on

- [Barycentric subdivision of singular chains](../../../../not-yet-classified/operators/singular-barycentric-subdivision.md)

## Proof depends on

- [Affine support and mesh after barycentric subdivision](../../../../not-yet-classified/geometry/barycentric-subdivision-chain-support-and-mesh.md)
- [Compactness of the standard simplex](../../../../../Geometry/convex-geometry/topology-of-the-standard-simplex/compact-standard-simplex.md)
- [A geometric diameter bound subordinate to an open cover](../../../../not-yet-classified/compact-cover/exists-pow-mul-diam-subordinate-of-compa.md)

## Sources

- Allen Hatcher, Algebraic Topology, Cambridge University Press,2002 — [source edition](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), Proposition 2.21, complete four-stage proof, printed pp.119–124.
