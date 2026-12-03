# Altitudes of an orthocentric tetrahedron

Let $V$ be a real inner product space and $P$ a Euclidean affine space over $V$ (a metric space that is a normed additive torsor over $V$), and let $A_0, A_1, A_2, A_3 \in P$ be affinely independent, the vertices of a tetrahedron. Suppose that the tetrahedron is [orthocentric](orthocentric-tetrahedra.md): each of its three pairs of opposite edges is orthogonal. Let $G = \tfrac14(A_0 + A_1 + A_2 + A_3)$ be its centroid and $O$ its circumcenter, the point of its affine span equidistant from the four vertices, and for each $i$ let the altitude from $A_i$ be the line through $A_i$ in the tetrahedron's affine span perpendicular to the opposite face. Then the four altitudes pass through the point

$$H = 2G - O,$$

the reflection of $O$ in $G$.

## Remarks

In Euclidean 3-space, the sources' setting, $H$ is the orthocenter of the tetrahedron. It is the only point common to the four altitudes, and it is the Monge point of the tetrahedron, the common point of its six Monge planes, each perpendicular to an edge and passing through the midpoint of the opposite edge (Edmonds–Hajja–Martini, §1.1; Havlicek–Weiß, §3).

## Proof sketch

Write $A, B, C, D$ for the vertices. The Monge plane of the edge $AB$, the plane of the affine span through the midpoint of $CD$ perpendicular to $AB$, contains the line $CD$ when $AB \perp CD$, and then contains the altitudes from $C$ and from $D$. So the altitude from $C$ lies in the Monge planes of $AB$, $AD$ and $BD$, whose normals span the direction of the plane $ABD$, and these three planes meet exactly in that altitude. All Monge planes pass through the Monge point ([Affine.Simplex.mongePoint_mem_mongePlane](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Euclidean/MongePoint.lean#L304 "Affine.Simplex.mongePoint_mem_mongePlane")), which is $2G - O$ for a tetrahedron ([Affine.Simplex.mongePoint_eq_smul_vsub_vadd_circumcenter](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Euclidean/MongePoint.lean#L81 "Affine.Simplex.mongePoint_eq_smul_vsub_vadd_circumcenter") with $n = 3$).

## Sources

- A. L. Edmonds, M. Hajja and H. Martini, [*Orthocentric simplices and their centers*](https://arxiv.org/abs/math/0508080v1), *Results in Mathematics* 47 (2005), 266–295, §1.1 (the Monge point of a simplex is the reflection of the circumcenter in the centroid and coincides with the orthocenter when the simplex is orthocentric) and §2 (the circumcenter, the centroid and the orthocenter of an orthocentric $d$-simplex lie on its Euler line, and the centroid divides the segment from the circumcenter to the orthocenter in the ratio $(d-1) : 2$).
- H. Havlicek and G. Weiß, *Altitudes of a tetrahedron and traceless quadratic forms*, *American Mathematical Monthly* 110 (2003), 679–693, [authors' preprint](https://www.geometrie.tuwien.ac.at/havlicek/pub/hoehen.pdf): Theorems 2 and 3 (two altitudes meet exactly when the corresponding opposite edges are orthogonal; if one altitude meets two others, all four are concurrent), §3 (the planes perpendicular to an edge through the midpoint of the opposite edge meet at the Monge point, which is the common point of concurrent altitudes) and §4 (the centroid is the midpoint of the circumcenter and the Monge point). Locators are to the linked preprint.
