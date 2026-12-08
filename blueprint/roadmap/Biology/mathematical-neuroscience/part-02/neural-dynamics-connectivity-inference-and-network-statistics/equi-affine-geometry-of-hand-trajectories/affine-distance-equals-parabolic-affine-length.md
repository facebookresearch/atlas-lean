# Affine distance equals parabolic affine length

This page asks what the equi-affine arc length is for the parabolic arc that joins two points with prescribed tangent lines. It compares that length with the affine distance, a quantity built from the area of the arc's support triangle.

Let $p_1, p_2 \in \mathbb{R}^2$ be the endpoints of a short convex arc $\Gamma$ whose tangent lines at $p_1$ and $p_2$ meet at $p_0$. Let $A = A(p_1, p_2)$ be the area of the **support triangle** $\Delta(p_1, p_0, p_2)$, which is the triangle with vertices $p_1$, $p_0$, $p_2$. The equi-affine arc length of $\Gamma$ is $\sigma(\Gamma) = \int_\Gamma \kappa^{1/3} ds$, where $s$ is the Euclidean arc length and $\kappa$ is the Euclidean curvature of $\Gamma$. The **affine distance** of the pair of line elements $(p_1, p_1p_0)$, $(p_2, p_0p_2)$, each a point with its tangent line, is defined as

$$d(p_1, p_2) = 2\, A(p_1, p_2)^{1/3}.$$

**Lemma.** If $\Gamma$ is the parabolic arc with this support triangle, then $\sigma(\Gamma) = 2 A^{1/3} = d(p_1, p_2)$.

## Expansion

The lemma can be checked on the quadratic Bezier parametrization $B(u) = (1-u)^2 p_1 + 2u(1-u) p_0 + u^2 p_2$, $u \in [0, 1]$, which traces the parabolic arc. With $a = p_0 - p_1$ and $b = p_2 - p_0$ one finds $B' = 2[(1-u) a + u b]$ and $B'' = 2(b - a)$. So $\det(B', B'') = 4 \det(a, b) = \pm 8A$ for every $u$, and $\sigma = \int_0^1 |\det(B', B'')|^{1/3} du = (8A)^{1/3}$. For the triangle with vertices $(0,0)$, $(0, 1/2)$, $(1/2, 0)$, the parabolic arc has $\sigma = 1$.

## Depends on

None.

## Proof depends on

None.

## Sources

- T. Flash and A. A. Handzel, *Affine differential geometry analysis of human arm movements*, Biological Cybernetics 96(6) (2007), 577-601. DOI: <https://doi.org/10.1007/s00422-007-0145-5>. PMCID: PMC2799626. Sect. 5.1, Lemma.
- W. Blaschke, *Vorlesungen über Differentialgeometrie II: Affine Differentialgeometrie*, Springer, Berlin (1923).
