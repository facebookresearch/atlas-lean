# Fuss's theorem

Call a quadrilateral $ABCD$ of the Euclidean plane *convex* if its diagonals $AC$ and $BD$, as closed segments, meet in a point interior to both. A circle with center $I$ and radius $r > 0$ is *inscribed* in a convex quadrilateral $ABCD$ if, for each side, the distance from $I$ to the line of the side is $r$ and the foot of the perpendicular from $I$ to that line lies on the closed side. Let $ABCD$ be a convex quadrilateral that has an inscribed circle, with center $I$ and radius $r$, and whose vertices lie on a circle with center $O$ and radius $R$ (a bicentric quadrilateral), and put $x = |OI|$. Then $x < R$ and

$$\frac{1}{(R - x)^2} + \frac{1}{(R + x)^2} = \frac{1}{r^2} .$$

Equivalently $(R^2 - x^2)^2 = 2 r^2 (R^2 + x^2)$, and hence $R \ge \sqrt{2}\, r$. Conversely, two circles one inside the other whose radii and distance of centers satisfy the relation carry a convex bicentric quadrilateral (Byerly, 1909), and then one through every point of the outer circle (Johnson, §124, Corollary). The triangle analogue is [Euler's relation](../../triangle-geometry/euler-oi.md) $x^2 = R^2 - 2Rr$.

Proof sketch: the classical proof combines the angle bisectors through $I$, the supplementary opposite angles of the cyclic quadrilateral and the power of $I$ with respect to the circumcircle, which Mathlib states as [`EuclideanGeometry.Sphere.mul_dist_eq_abs_power`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Euclidean/Sphere/Power.lean#L255 "EuclideanGeometry.Sphere.mul_dist_eq_abs_power").

## Depends on

- [Euler's theorem on the circumcenter–incenter distance](../../triangle-geometry/euler-oi.md): the triangle analogue named after the statement.

## Proof depends on

None among the pages; the proof sketch above uses the angle bisectors through $I$, the supplementary opposite angles of a cyclic quadrilateral and the power of a point, which Mathlib proves.

## Sources

- R. A. Johnson, *Modern Geometry: An Elementary Treatise on the Geometry of the Triangle and the Circle*, Houghton Mifflin, 1929, §124, p. 95 (if two circles admit a quadrilateral inscribed in one and circumscribed about the other, they admit infinitely many, with any point of the first circle as a vertex) and §125, pp. 95–96 (for such circles of radii $r$ and $\rho$ at distance $d$, $1/(r - d)^2 + 1/(r + d)^2 = 1/\rho^2$).
- W. E. Byerly, The in- and-circumscribed quadrilateral, *Annals of Mathematics* 10 (1909) 123–128, pp. 123–126 (Fuss's condition is necessary and sufficient for a quadrilateral inscribed in one circle and circumscribed about the other).
- S. Tabachnikov, *Geometry and Billiards*, Student Mathematical Library 30, American Mathematical Society, 2005, Section 4.1, Exercise 4.8 (b) (the condition $(R^2 - a^2)^2 = 2r^2(R^2 + a^2)$ for a 4-periodic configuration) and Exercise 4.8 (a) (Euler's condition $a^2 = R^2 - 2rR$ for triangles).
- *Bicentric quadrilateral*, Wikipedia, https://en.wikipedia.org/wiki/Bicentric_quadrilateral, section "Fuss's theorem".
