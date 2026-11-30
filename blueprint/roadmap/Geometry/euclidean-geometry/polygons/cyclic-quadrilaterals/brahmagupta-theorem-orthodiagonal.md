# Brahmagupta's theorem

Let $A, B, C, D$ be pairwise distinct points of a circle in the Euclidean plane such that the lines $AC$ and $BD$ are perpendicular, and let $M$ be their intersection point. Then the line through $M$ perpendicular to $BC$ passes through the midpoint of $AD$.

The four points may lie on the circle in any order. In the usual figure $ABCD$ is a convex orthodiagonal cyclic quadrilateral, and the perpendicular from $M$ to one side bisects the opposite side. With $M$ as origin, $A = (a, 0)$, $C = (c, 0)$, $B = (0, b)$, $D = (0, d)$, the power of the point $M$ with respect to the circle gives $ac = bd$, with signs, whether $M$ is inside or outside the circle (Mathlib's [`EuclideanGeometry.mul_dist_eq_mul_dist_of_cospherical`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Euclidean/Sphere/Power.lean#L109 "EuclideanGeometry.mul_dist_eq_mul_dist_of_cospherical")), which is exactly the condition for the midpoint $(a/2, d/2)$ to lie on the line through $M$ with direction $(b, c)$ perpendicular to $BC$. This is distinct from [Brahmagupta's formula](../brahmagupta-area.md) for the area.

## Depends on

None among the pages; the statement uses only a circle, lines and midpoints.

## Proof depends on

None among the pages; the coordinate argument above uses the power of a point along two lines, which Mathlib proves.

## Sources

- *Brahmagupta theorem*, Wikipedia, https://en.wikipedia.org/wiki/Brahmagupta_theorem.
- A. Bogomolny, *Brahmagupta's theorem*, Cut the Knot, <https://www.cut-the-knot.org/Curriculum/Geometry/Brahmagupta.shtml>.
