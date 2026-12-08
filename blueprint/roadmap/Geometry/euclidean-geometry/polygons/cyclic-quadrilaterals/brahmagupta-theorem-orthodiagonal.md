# Brahmagupta's theorem

Let $ABCD$ be a convex quadrilateral inscribed in a circle of the Euclidean plane, that is, $A, B, C, D$ are pairwise distinct points of the circle whose diagonals $AC$ and $BD$, as closed segments, meet in a point $M$ interior to both, and suppose that $AC$ and $BD$ are perpendicular. Then the line through $M$ perpendicular to the side $BC$ passes through the midpoint of the opposite side $AD$.

So in a convex orthodiagonal cyclic quadrilateral the perpendicular from the intersection of the diagonals to one side bisects the opposite side. With $M$ as origin, $A = (a, 0)$, $C = (c, 0)$, $B = (0, b)$, $D = (0, d)$, the power of the point $M$ with respect to the circle gives $|MA| \cdot |MC| = |MB| \cdot |MD|$ (Mathlib's [`EuclideanGeometry.mul_dist_eq_mul_dist_of_cospherical`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Euclidean/Sphere/Power.lean#L109 "EuclideanGeometry.mul_dist_eq_mul_dist_of_cospherical")), and as $M$ lies inside both chords this is $ac = bd$ with signs, which is exactly the condition for the midpoint $(a/2, d/2)$ to lie on the line through $M$ with direction $(b, c)$ perpendicular to $BC$. This is distinct from [Brahmagupta's formula](../brahmagupta-area.md) for the area.

## Expansion

Statement prerequisites:

None among the pages; the statement uses only a circle, lines and midpoints.

Proof prerequisites:

None among the pages; the coordinate argument above uses the power of a point along two lines, which Mathlib proves.

## Sources

- M. N. Murthy, *Brahmagupta's theorem*, At Right Angles (Azim Premji University), November 2019, pp. 27–28, <https://publications.azimpremjiuniversity.edu.in/2129/> (in a cyclic quadrilateral whose diagonals are perpendicular, the line through their intersection perpendicular to one side bisects the opposite side, with a synthetic proof).
- H. Humenberger, *Two further characterizations of orthodiagonal quadrilaterals*, Elem. Math. 81 (2026), 8–17, doi:10.4171/EM/554, Theorem 1 (the maltitudes of a cyclic quadrilateral, the lines from the midpoint of a side perpendicular to the opposite side, meet in its anticenter, which for an orthodiagonal cyclic quadrilateral is the intersection point of the diagonals).
- K. S. Kedlaya, *Geometry Unbound*, version of 17 January 2006, <https://kskedlaya.org/geometryunbound/gu-060118.pdf>, Section 8.2, Problem 2 (Brahmagupta: in a cyclic quadrilateral with perpendicular diagonals, the line through the intersection of the diagonals and the midpoint of any side is perpendicular to the opposite side).
- *Brahmagupta theorem*, Wikipedia, https://en.wikipedia.org/wiki/Brahmagupta_theorem.
- A. Bogomolny, *Brahmagupta's theorem*, Cut the Knot, <https://www.cut-the-knot.org/Curriculum/Geometry/Brahmagupta.shtml>.
