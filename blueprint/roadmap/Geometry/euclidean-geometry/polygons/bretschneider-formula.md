# Bretschneider's formula

Let $ABCD$ be a quadrilateral of the Euclidean plane whose diagonals $AC$ and $BD$, as closed segments, meet in a point interior to both (a convex quadrilateral). Let $a = |AB|$, $b = |BC|$, $c = |CD|$, $d = |DA|$, $s = \tfrac12 (a + b + c + d)$, let $\alpha = \angle DAB$ and $\gamma = \angle BCD$ be the (unoriented) angles at $A$ and $C$, and let $K = [ABD] + [BCD]$ be the area of $ABCD$, the sum of the areas of the triangles cut off by the diagonal $BD$. Then

$$K^2 = (s - a)(s - b)(s - c)(s - d) - abcd \cos^2\!\left(\frac{\alpha + \gamma}{2}\right).$$

The same holds with the angles at $B$ and $D$, since the four angles sum to $2\pi$. For a cyclic quadrilateral $\alpha + \gamma = \pi$ and the formula becomes [Brahmagupta's formula](brahmagupta-area.md); formally setting $d = 0$ gives Heron's formula. Proof sketch: write $2K = ad \sin\alpha + bc \sin\gamma$ and eliminate $|BD|^2$ between the two laws of cosines in triangles $ABD$ and $CBD$ (Mathlib's [`EuclideanGeometry.dist_sq_eq_dist_sq_add_dist_sq_sub_two_mul_dist_mul_dist_mul_cos_angle`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Euclidean/Triangle.lean#L240 "EuclideanGeometry.dist_sq_eq_dist_sq_add_dist_sq_sub_two_mul_dist_mul_dist_mul_cos_angle")).

## Depends on

None among the pages; the quadrilateral, its sides, angles and area are defined in the statement.

## Proof depends on

None among the pages; the proof sketch above uses the law of cosines and the formula $\tfrac12 xy \sin\theta$ for the area of a triangle.

## Sources

- *Bretschneider's formula*, Wikipedia, https://en.wikipedia.org/wiki/Bretschneider%27s_formula, sections "Formulation" and "Proof".
- S. L. Loney, *Plane Trigonometry*, Cambridge University Press, 1893, Art. 221, pp. 251–252 (for any quadrilateral with sides $a, b, c, d$ and two opposite angles of sum $2\alpha$, the area $A$ satisfies $A^2 = (s - a)(s - b)(s - c)(s - d) - abcd \cos^2 \alpha$; Corollary 1, $d$ zero, gives the triangle formula; Corollary 2, the cyclic case) and Art. 219 (the cyclic quadrilateral).
