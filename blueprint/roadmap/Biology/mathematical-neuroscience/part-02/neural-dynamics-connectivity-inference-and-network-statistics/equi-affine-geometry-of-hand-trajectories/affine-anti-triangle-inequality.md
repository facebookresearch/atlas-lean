# Affine anti-triangle inequality

This page asks how the affine distance between two line elements changes when a short convex arc that joins them is split at an interior point into two smaller arcs. The affine distance is built from the area of each arc's support triangle.

Let $p_1, p_2 \in \mathbb{R}^2$ be the endpoints of a short convex arc $\Gamma$ whose tangent lines at $p_1$ and $p_2$ meet at $p_0$. Let $A = A(p_1, p_2)$ be the area of the **support triangle** $\Delta(p_1, p_0, p_2)$, which is the triangle with vertices $p_1$, $p_0$, $p_2$. The **affine distance** of the pair of line elements $(p_1, p_1p_0)$, $(p_2, p_0p_2)$, each a point with its tangent line, is defined as

$$d(p_1, p_2) = 2\, A(p_1, p_2)^{1/3}.$$

For an interior point $p$ of $\Gamma$, the tangent at $p$ meets the tangent $p_1p_0$ at $p_a$ and the tangent $p_0p_2$ at $p_b$. The subarc $(p_1, p)$ then has support triangle $\Delta(p_1, p_a, p)$, and the subarc $(p, p_2)$ has support triangle $\Delta(p, p_b, p_2)$. The numbers $d(p_1, p)$ and $d(p, p_2)$ are twice the cube roots of the areas of these two triangles. "The parabola" means the parabolic arc with support triangle $\Delta(p_1, p_0, p_2)$.

**Theorem (affine anti-triangle inequality).** If $p$ is an interior point of $\Gamma$, so that the subarcs $(p_1, p)$ and $(p, p_2)$ have support triangles cut out by the tangent at $p$, then $d(p_1, p) + d(p, p_2) \le d(p_1, p_2)$, with equality for the parabola.

## Expansion

The parabolic arc is traced by the quadratic Bezier parametrization $B(u) = (1-u)^2 p_1 + 2u(1-u) p_0 + u^2 p_2$, $u \in [0, 1]$. The equality case is the de Casteljau subdivision of the Bezier curve, which makes the affine distance additive along a parabola.

## Depends on

None.

## Proof depends on

None.

## Sources

- T. Flash and A. A. Handzel, *Affine differential geometry analysis of human arm movements*, Biological Cybernetics 96(6) (2007), 577-601. DOI: <https://doi.org/10.1007/s00422-007-0145-5>. PMCID: PMC2799626. Sect. 5.1, Theorem 2 (inequality (38)).
