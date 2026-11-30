# Miquel point of four lines

Let $\ell_1, \ell_2, \ell_3, \ell_4$ be four lines in the Euclidean plane, no two parallel and no three through a common point, and for $i \ne j$ let $P_{ij} = P_{ji}$ be the intersection point of $\ell_i$ and $\ell_j$. The six points $P_{ij}$ are pairwise distinct. For each three indices $i < j < k$ the points $P_{ij}$, $P_{ik}$, $P_{jk}$ are the vertices of a nondegenerate triangle; let $\Gamma_{ijk}$ be its circumcircle. Then the four circles $\Gamma_{123}$, $\Gamma_{124}$, $\Gamma_{134}$ and $\Gamma_{234}$ pass through a common point, the *Miquel point* of the four lines.

Proof sketch: apply Miquel's theorem to the triangle $P_{12} P_{13} P_{23}$ of the lines $\ell_1, \ell_2, \ell_3$, cut by $\ell_4$ at $P_{14}$, $P_{24}$, $P_{34}$: the circles $\Gamma_{124}$, $\Gamma_{134}$, $\Gamma_{234}$ have a common point. Apply it again to the triangle of $\ell_1, \ell_2, \ell_4$, cut by $\ell_3$: $\Gamma_{123}$, $\Gamma_{134}$, $\Gamma_{234}$ have a common point. Neither common point is $P_{34}$, since $P_{34}$, $P_{14}$, $P_{24}$ lie on $\ell_4$ and $P_{34}$, $P_{13}$, $P_{23}$ on $\ell_3$, and a circle meets a line in at most two points; so both are the second common point of $\Gamma_{134}$ and $\Gamma_{234}$, which meet at $P_{34}$ and in at most one other point.

## Depends on

None among the pages; the four lines, their intersection points and the circumcircles are defined in the statement.

## Proof depends on

- [Miquel's theorem](../../circles-and-conics/miquel-theorem.md): applied twice, as in the proof sketch.

## Related results

Let $A, B, C, D$ be pairwise distinct points, no three collinear, with $AB \nparallel CD$ and $AD \nparallel BC$, so that the four side lines $AB$, $BC$, $CD$, $DA$ have no two parallel and no three concurrent, and let $Q = AB \cap CD$ and $R = AD \cap BC$. The Miquel point of the four side lines is the center of the spiral similarity carrying $A$ to $B$ and $D$ to $C$, and of the one carrying $A$ to $D$ and $B$ to $C$ (Zhao, Section 4, Fact 7, via the [center of a spiral similarity](../../circles-and-conics/similarity-and-homothety/spiral-similarity-center.md)), and it lies on the line $QR$ if and only if $ABCD$ is cyclic (Zhao, Section 3, Fact 3, by angles in the same segment).

## Sources

- Y. Zhao, *Cyclic quadrilaterals: the big picture*, Winter Camp 2009 notes, <https://yufeizhao.com/olympiad/cyclic_quad.pdf>, Section 3, Facts 2 and 3, and Section 4, Fact 7.
- R. A. Johnson, *Modern Geometry: An Elementary Treatise on the Geometry of the Triangle and the Circle*, Houghton Mifflin, 1929, §196, p. 139 (the circumscribed circles of the four triangles formed by four lines in general position are concurrent, from Miquel's theorem).
- *Miquel's theorem*, Wikipedia, https://en.wikipedia.org/wiki/Miquel%27s_theorem, section "Miquel and Steiner's quadrilateral theorem".
