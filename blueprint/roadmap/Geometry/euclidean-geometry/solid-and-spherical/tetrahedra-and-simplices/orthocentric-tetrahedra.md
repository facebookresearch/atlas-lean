# Orthocentric tetrahedra

Let $A, B, C, D \in \mathbb{R}^3$ be affinely independent, and write $XY = \lVert X - Y \rVert$. The following are equivalent:

1. $AB \perp CD$ and $AC \perp BD$, that is, $\langle B - A, D - C \rangle = 0$ and $\langle C - A, D - B \rangle = 0$;
2. all three pairs of opposite edges are perpendicular: in addition $\langle D - A, C - B \rangle = 0$;
3. the sums of the squares of opposite edges agree: $AB^2 + CD^2 = AC^2 + BD^2 = AD^2 + BC^2$.

A tetrahedron with these properties is called orthocentric. Its four altitudes, the lines through each vertex perpendicular to the plane of the opposite face, then pass through one point $H$, and $H = 2G - O$, where $G = \tfrac14(A + B + C + D)$ is the centroid and $O$ the circumcenter: $H$ is the reflection of $O$ in $G$.

The equivalence of 1 and 2 holds because $\langle B - A, D - C \rangle + \langle C - A, B - D \rangle + \langle D - A, C - B \rangle = 0$ for any four points, and that of 2 and 3 because $AC^2 + BD^2 - AD^2 - BC^2 = 2\langle B - A, C - D \rangle$, and similarly for the other pairs.

For the altitudes, the Monge plane of the edge $AB$, the plane through the midpoint of $CD$ perpendicular to $AB$, contains the line $CD$ when $AB \perp CD$, and then contains the altitudes from $C$ and from $D$; so the altitude from $C$ lies in the Monge planes of $AB$, $AD$ and $BD$, whose normals span the direction of the plane $ABD$, and these three planes meet exactly in that altitude. All Monge planes pass through the Monge point ([Affine.Simplex.mongePoint_mem_mongePlane](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Euclidean/MongePoint.lean#L304 "Affine.Simplex.mongePoint_mem_mongePlane")), which is $2G - O$ for a tetrahedron ([Affine.Simplex.mongePoint_eq_smul_vsub_vadd_circumcenter](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Euclidean/MongePoint.lean#L81 "Affine.Simplex.mongePoint_eq_smul_vsub_vadd_circumcenter") with $n = 3$).

## Depends on

None. Altitudes, the centroid and the circumcenter are defined in the statement.

## Proof depends on

None. The argument above uses only the identities stated there and the Mathlib facts it links.

## Sources

- A. L. Edmonds, M. Hajja and H. Martini, [*Orthocentric simplices and their centers*](https://arxiv.org/abs/math/0508080v1), *Results in Mathematics* 47 (2005), 266–295, §1.1 (the Monge point and orthocenter; for a tetrahedron, $H=2G-O$), §2 (perpendicular opposite edges and concurrence), and Theorem 3.1(a) (the dot-product characterization). Expanding the dot products as half a difference of squared edge lengths gives item 3.
- H. Havlicek and G. Weiß, *Altitudes of a tetrahedron and traceless quadratic forms*, *American Mathematical Monthly* 110 (2003), 679–693, [authors' preprint](https://www.geometrie.tuwien.ac.at/havlicek/pub/hoehen.pdf): identity (5) and Theorems 2–3 show that two perpendicular opposite-edge pairs force the third and that the altitudes concur; §§3–4 identify that point as the Monge point and the centroid as the midpoint of it and the circumcenter. Locators are to the linked preprint.
