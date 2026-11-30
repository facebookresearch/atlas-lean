# Image of a circle under inversion

Let $c$ be a point of the Euclidean plane and $R > 0$, and let $\iota(x) = c + \dfrac{R^2}{|x - c|^2}(x - c)$ for $x \ne c$ be the inversion with center $c$ and radius $R$ ([`EuclideanGeometry.inversion`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Euclidean/Inversion/Basic.lean#L45 "EuclideanGeometry.inversion")). Let $\omega$ be the circle with center $y$ and radius $\rho > 0$, and suppose that $c \notin \omega$, that is, $d = |y - c| \ne \rho$. Then $\iota$ maps $\omega$ bijectively onto the circle with center

$$c + \frac{R^2}{d^2 - \rho^2}\,(y - c)$$

and radius

$$\frac{R^2 \rho}{|d^2 - \rho^2|},$$

which again does not pass through $c$.

If $y = c$ the image is the circle with center $c$ and radius $R^2/\rho$. If $y \ne c$, the center of the image circle lies on the ray from $c$ through $y$ when $c$ is outside $\omega$ and on the opposite ray when $c$ is inside, and it is not the image of $y$. Classically, a circle through $c$ with $c$ removed is mapped onto a line, and a line not through $c$ onto a circle through $c$ with $c$ removed. Mathlib's inversion sends $c$ to itself, so its statements differ by that point: [`EuclideanGeometry.image_inversion_sphere_dist_center`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Euclidean/Inversion/ImageHyperplane.lean#L80 "EuclideanGeometry.image_inversion_sphere_dist_center") gives the image of a whole circle through $c$ as the line together with the point $c$, and [`EuclideanGeometry.image_inversion_perpBisector`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Euclidean/Inversion/ImageHyperplane.lean#L68 "EuclideanGeometry.image_inversion_perpBisector") gives the image of a line, written as a perpendicular bisector, as the circle through $c$ with $c$ removed. Lines through $c$ are mapped into themselves.

Proof sketch: for $x \in \omega$, expand $|\iota(x) - c'|^2$ with $c'$ the claimed center, using $|x - c|^2 = |x - y|^2 + 2\langle x - y, y - c\rangle + d^2$ and $|x - y| = \rho$; surjectivity follows from $\iota \circ \iota = \mathrm{id}$ off $c$.

## Depends on

None among the pages; inversion is Mathlib's definition, written out in the statement.

## Proof depends on

None among the pages; the proof sketch above is a computation.

## Sources

- K. S. Kedlaya, *Geometry Unbound*, version of 18 January 2006, <https://kskedlaya.org/geometryunbound/gu-060118.pdf>, Theorem 10.1.2.
- *Inversive geometry*, Wikipedia, https://en.wikipedia.org/wiki/Inversive_geometry, sections "Properties" and "Transforming circles into circles" (center $a/(a^2 - r^2)$ and radius $r/|a^2 - r^2|$ for unit radius of inversion).
