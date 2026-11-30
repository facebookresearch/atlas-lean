# Fuss's theorem

Call a quadrilateral $ABCD$ of the Euclidean plane *convex* if its diagonals $AC$ and $BD$, as closed segments, meet in a point interior to both. A circle with center $I$ and radius $r > 0$ is *inscribed* in a convex quadrilateral $ABCD$ if, for each side, the distance from $I$ to the line of the side is $r$ and the foot of the perpendicular from $I$ to that line lies on the closed side. Let $ABCD$ be a convex quadrilateral that has an inscribed circle, with center $I$ and radius $r$, and whose vertices lie on a circle with center $O$ and radius $R$ (a bicentric quadrilateral), and put $x = |OI|$. Then $x < R$ and

$$\frac{1}{(R - x)^2} + \frac{1}{(R + x)^2} = \frac{1}{r^2} .$$

Equivalently $(R^2 - x^2)^2 = 2 r^2 (R^2 + x^2)$, and hence $R \ge \sqrt{2}\, r$, with equality exactly for the square. Conversely, two circles one inside the other whose radii and distance of centers satisfy the relation carry a convex bicentric quadrilateral (Byerly, 1909), and then, by [Poncelet's porism](../../circles-and-conics/poncelet-porism-circles.md), one through every point of the outer circle. The triangle analogue is Euler's relation $x^2 = R^2 - 2Rr$.

Proof sketch: the classical proof combines the angle bisectors through $I$, the supplementary opposite angles of the cyclic quadrilateral and the power of $I$ with respect to the circumcircle, which Mathlib states as [`EuclideanGeometry.Sphere.mul_dist_eq_abs_power`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Euclidean/Sphere/Power.lean#L255 "EuclideanGeometry.Sphere.mul_dist_eq_abs_power").

## Depends on

None among the pages; bicentric quadrilaterals are defined in the statement.

## Proof depends on

None among the pages; the proof sketch above uses the angle bisectors through $I$, the supplementary opposite angles of a cyclic quadrilateral and the power of a point, which Mathlib proves.

## Sources

- *Bicentric quadrilateral*, Wikipedia, https://en.wikipedia.org/wiki/Bicentric_quadrilateral, section "Fuss's theorem" (with W. E. Byerly, *The in- and circumscribed quadrilateral*, Annals of Mathematics 10 (1909), 123–128, for the converse).
