# Dandelin spheres

Work in Euclidean space $\mathbb{R}^3$. Let $S$ be a point, $v$ a unit vector and $0 < \theta < \pi/2$, and let

$$K = \{X : \langle X - S, v \rangle = |X - S| \cos\theta\}$$

be the nappe of the right circular cone with apex $S$, axis direction $v$ and half-angle $\theta$. Let $E$ be a plane with unit normal $n$ such that $S \notin E$, $|\langle n, v \rangle| > \sin\theta$ (the plane makes an angle greater than $\theta$ with the axis) and $E \cap K \ne \emptyset$. Then there are points $F_1, F_2 \in E$ and a real number $a$ with $|F_1 F_2| < 2a$ such that

$$E \cap K = \{X \in E : |XF_1| + |XF_2| = 2a\},$$

and for $i = 1, 2$ there is a sphere with center on the axis $\{S + t v : t > 0\}$ that touches $E$ exactly at $F_i$ and is tangent to every ray $\{S + t w : t \ge 0\} \subseteq K$ of the cone. So the section is an ellipse whose foci are the points where the two inscribed spheres touch the plane.

Proof (Dandelin): from a point of $E \cap K$, the segment to $F_i$ and the segment along the generator to the circle where the $i$-th sphere touches the cone are tangent segments to the same sphere, hence equal, and the two circles cut every generator a constant distance apart. When the section is not a circle, that is, when $E$ is not perpendicular to the axis, the planes of the two circles meet $E$ in the two directrices; for $E$ perpendicular to the axis the section is a circle, $F_1 = F_2$ is its center, and these parallel planes do not meet $E$. Planes at an angle less than $\theta$ with the axis give hyperbolas, and the angle $\theta$ gives parabolas, with one sphere.

## Depends on

None among the pages; the cone, the plane and the ellipse are defined in the statement.

## Proof depends on

None among the pages; Dandelin's argument in the statement's last paragraph uses the equality of tangent segments from a point to a sphere, which Mathlib proves in any dimension.

## Sources

- *Dandelin spheres*, Wikipedia, https://en.wikipedia.org/wiki/Dandelin_spheres, sections "Proof that the intersection curve has constant sum of distances to foci" and "Proof of the focus-directrix property".
- K. S. Kedlaya, *Geometry Unbound*, version of 18 January 2006, <https://kskedlaya.org/geometryunbound/gu-060118.pdf>, Theorem 11.3.1 and its proof.
