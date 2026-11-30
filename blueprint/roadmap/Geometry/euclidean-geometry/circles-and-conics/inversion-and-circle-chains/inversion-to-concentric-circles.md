# Inverting two disjoint circles into concentric circles

Let $\alpha$ and $\beta$ be circles in the Euclidean plane with distinct centers and positive radii that have no common point. Then there are a point $c$, on neither circle, and a radius $R > 0$ such that the inversion with center $c$ and radius $R$ maps $\alpha$ and $\beta$ onto two circles with the same center.

The point $c$ can be taken to be either of the two *limiting points* (Poncelet points) of $\alpha$ and $\beta$, and any $R > 0$ works. With the center of $\alpha$ at $0$, the center of $\beta$ at $d > 0$ on a coordinate line through both centers, and radii $r$ and $s$, the limiting points are the two roots $t$ of

$$d\,t^2 - (d^2 + r^2 - s^2)\,t + d\,r^2 = 0,$$

whose discriminant $(d^2 + r^2 - s^2)^2 - 4 d^2 r^2$ is positive exactly when the circles are disjoint. If one circle lies inside the other, one limiting point lies inside the inner circle and the other outside the outer circle.

Proof sketch: for $c$ on the line of centers and on neither circle, the image of a circle with center $O$ and radius $\rho$ has center $c + \frac{R^2}{|O - c|^2 - \rho^2}(O - c)$, and equating the two image centers is the quadratic above; at a root, $c$ lies on neither circle, since $t = \pm r$ would make the discriminant zero.

The Möbius-transformation form of this result, that some element of $\mathrm{GL}_2(\mathbb{C})$ acting on the Riemann sphere maps two disjoint circles of $\mathbb{C}$ onto two concentric circles, is ATLAS's [`Complex.exists_smul_sphere_eq_concentric_of_disjoint`](https://github.com/facebookresearch/atlas-lean/blob/e1315d5188eff3aa93488c7e0d676022cd4786de/MathlibExt/Analysis/Complex/MoebiusConcentricCircles.lean#L132); it follows from the inversion form by composing with a reflection in a line through the common center.

Concentric circles are excluded only because they need no inversion; circles that meet cannot be inverted into concentric ones, as inversion preserves the number of common points.

## Depends on

None among the pages; inversions and circles are defined in the statement.

## Proof depends on

- [Image of a circle under inversion](inversion-image-of-circle.md): the explicit center of the image of a circle that avoids the center of inversion.

## Sources

- K. S. Kedlaya, *Geometry Unbound*, version of 18 January 2006, <https://kskedlaya.org/geometryunbound/gu-060118.pdf>, Section 10.1, Problem 9, used in the proof of Theorem 10.2.2.
- *Inversive geometry*, Wikipedia, https://en.wikipedia.org/wiki/Inversive_geometry, section "Inversion in a circle", subsection "Application" ("Any two non-intersecting circles may be inverted into concentric circles").
