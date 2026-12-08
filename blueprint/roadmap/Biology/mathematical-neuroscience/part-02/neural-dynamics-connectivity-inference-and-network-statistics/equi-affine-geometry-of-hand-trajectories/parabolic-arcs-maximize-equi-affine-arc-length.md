# Parabolic arcs maximize equi-affine arc length

This page considers all short convex arcs that join two points with prescribed tangent lines at those points. It asks which of these arcs has the largest equi-affine arc length, and how large that length can be in terms of the support triangle.

Let $p_1, p_2 \in \mathbb{R}^2$ be the endpoints of a short convex arc $\Gamma$ whose tangent lines at $p_1$ and $p_2$ meet at $p_0$. Let $A = A(p_1, p_2)$ be the area of the **support triangle** $\Delta(p_1, p_0, p_2)$, which is the triangle with vertices $p_1$, $p_0$, $p_2$. The equi-affine arc length of $\Gamma$ is $\sigma(\Gamma) = \int_\Gamma \kappa^{1/3} ds$, where $s$ is the Euclidean arc length and $\kappa$ is the Euclidean curvature of $\Gamma$. The two line elements are $(p_1, p_1p_0)$ and $(p_2, p_0p_2)$, each a point with a line through it. An arc interpolates them when it passes through $p_1$ and $p_2$ and is tangent to $p_1p_0$ at $p_1$ and to $p_0p_2$ at $p_2$. The **affine distance** of the two line elements is $d(p_1, p_2) = 2\, A(p_1, p_2)^{1/3}$.

**Theorem.** With this notation, among all short arcs interpolating the two line elements, the parabolic arc maximizes the equi-affine arc length: $\sigma(\Gamma) \le 2 A^{1/3}$.

## Expansion

Refining a partition of a general arc makes the sum of affine distances non-increasing, by the [affine anti-triangle inequality](affine-anti-triangle-inequality.md), and convergent to the affine arc length, which gives the theorem. For the triangle with vertices $(0,0)$, $(0, 1/2)$, $(1/2, 0)$, the parabolic arc has $\sigma = 1$, while the quarter circle of radius $1/2$ with the same support triangle has $\sigma = 2^{1/3} \pi / 4 \approx 0.99$.

## Depends on

- [Affine distance equals parabolic affine length](affine-distance-equals-parabolic-affine-length.md)

## Proof depends on

- [Affine anti-triangle inequality](affine-anti-triangle-inequality.md)
- [Affine distance equals parabolic affine length](affine-distance-equals-parabolic-affine-length.md)

## Sources

- T. Flash and A. A. Handzel, *Affine differential geometry analysis of human arm movements*, Biological Cybernetics 96(6) (2007), 577-601. DOI: <https://doi.org/10.1007/s00422-007-0145-5>. PMCID: PMC2799626. Sect. 5.1, Theorem 3.
