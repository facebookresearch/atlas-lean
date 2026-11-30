# Prismatoidal formula

Let $h > 0$ and let $P \subset \mathbb{R}^3$ be a convex polytope all of whose vertices lie in the two planes $\{z = 0\}$ and $\{z = h\}$, each containing at least one vertex. For $0 \le t \le h$ let $a(t)$ be the area (two-dimensional Lebesgue measure) of the section $P \cap \{z = t\}$, and put $A_1 = a(0)$, $A_2 = a(h/2)$, $A_3 = a(h)$. Then

$$
\operatorname{vol}(P) = \frac{h}{6}\,\bigl(A_1 + 4A_2 + A_3\bigr).
$$

The bases may be degenerate ($A_1$ or $A_3$ may be $0$, as for a pyramid or a wedge), so the formula covers prisms, pyramids, frusta, wedges, antiprisms and cupolae.

By Fubini's theorem $\operatorname{vol}(P) = \int_0^h a(t)\,dt$, and $a$ is a polynomial of degree at most $2$ (see Expansion), so Simpson's rule computes the integral exactly.

## Depends on

None. The statement uses only a convex polytope, its vertices and the areas of its sections by horizontal planes.

## Proof depends on

- [Error of Simpson's rule](../../../../Analysis/numerical-analysis/numerical-quadrature/simpson-rule-error.md): Simpson's rule is exact for polynomials of degree at most $3$.

## Expansion

A sound expansion specifies the following prerequisites and links their statements.

- The section $P \cap \{z = sh\}$, for $0 \le s \le 1$, is the Minkowski combination $(1 - s) P_0 + s P_1$ of the two bases $P_0 = P \cap \{z = 0\}$ and $P_1 = P \cap \{z = h\}$, lifted to height $sh$.
- For nonempty convex polygons $K, L \subset \mathbb{R}^2$ and $s \in [0, 1]$, $\operatorname{area}((1 - s)K + sL) = (1 - s)^2 \operatorname{area}(K) + s(1 - s)\, M(K, L) + s^2 \operatorname{area}(L)$, with $M$ the [mixed area](../../../../AlgebraicGeometry/varieties-and-projective-geometry/bernstein-s-theorem-on-sparse-polynomial-systems/mixed-area.md); in particular $a$ is a polynomial of degree at most $2$ in $t$.

## Sources

- Wikipedia, *Prismatoid*, revision 1387782300 (25 November 2026), section "Volume": $V = h(A_1 + 4A_2 + A_3)/6$ for a convex polyhedron with all vertices in two parallel planes, $A_2$ the midway section, proved by Simpson's rule since the section area is at most quadratic in the height.
