# Inverting two disjoint circles into concentric circles

Let $\alpha$ and $\beta$ be circles in the Euclidean plane with distinct centers and positive radii that have no common point. Then there are a point $c$, on neither circle, and a radius $R > 0$ such that the inversion with center $c$ and radius $R$ maps $\alpha$ and $\beta$ onto two circles with the same center.

The point $c$ can be taken to be either of the two *limiting points* (Poncelet points) of $\alpha$ and $\beta$, and any $R > 0$ works. With the center of $\alpha$ at $0$, the center of $\beta$ at $d > 0$ on a coordinate line through both centers, and radii $r$ and $s$, the limiting points are the two roots $t$ of

$$d\,t^2 - (d^2 + r^2 - s^2)\,t + d\,r^2 = 0,$$

that is, the two points at distance $\sqrt{p}$ on either side of the point $L$ where the radical axis meets the line of centers, where $L$ has coordinate $\ell = (d^2 + r^2 - s^2)/(2d)$ on that line and $p = \ell^2 - r^2$ is the power of $L$ with respect to either circle; the discriminant $(d^2 + r^2 - s^2)^2 - 4 d^2 r^2 = 4 d^2 p$ is positive exactly when the circles are disjoint. The limiting points are inverse to each other with respect to each of $\alpha$ and $\beta$, so if one circle lies inside the other, one limiting point lies inside the inner circle and the other outside the outer circle.

Proof sketch: for $c$ on the line of centers and on neither circle, the image of a circle with center $O$ and radius $\rho$ has center $c + \frac{R^2}{|O - c|^2 - \rho^2}(O - c)$, and equating the two image centers is the quadratic above; at a root, $c$ lies on neither circle, since $t = \pm r$ would make the discriminant zero.

Concentric circles are excluded only because they need no inversion; circles that meet cannot be inverted into concentric ones, as inversion preserves the number of common points.

## Depends on

- [Radical axis theorem](../radical-axes-and-coaxal-circles/radical-axis-theorem.md): the point $L$ where the radical axis meets the line of centers.

## Proof depends on

- [Image of a circle under inversion](inversion-image-of-circle.md): the explicit center of the image of a circle that avoids the center of inversion.

## Sources

- K. S. Kedlaya, *Geometry Unbound*, version of 17 January 2006, <https://kskedlaya.org/geometryunbound/gu-060118.pdf>, Section 10.1, Problem 9, used in the proof of Theorem 10.2.2.
- *Inversive geometry*, Wikipedia, https://en.wikipedia.org/wiki/Inversive_geometry, section "Inversion in a circle", subsection "Application" ("Any two non-intersecting circles may be inverted into concentric circles").
- R. A. Johnson, *Modern Geometry: An Elementary Treatise on the Geometry of the Triangle and the Circle*, Houghton Mifflin, 1929, §45, pp. 31–32 (the radical axis and the signed distances of the centers from it), §51, pp. 35–36 (the limiting points of a coaxal system of non-intersecting circles, the ends of a diameter of a circle orthogonal to every circle of the system), §79, p. 54 (two non-intersecting mutually inverse circles have inverse limiting points) and §81 (d), pp. 55–56 (two circles that do not intersect are inverted into concentric circles if either limiting point of their coaxal system is taken as center of inversion).
- S. L. Loney, *The Elements of Coordinate Geometry*, Macmillan, 1905, Arts. 188–189 (the coaxal system $x^2 + y^2 - 2gx + c = 0$ and its limiting points $(\pm\sqrt{c}, 0)$, real exactly when the circles do not meet in real points).
