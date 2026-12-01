# Centers of similitude of two circles

Let $\omega_1$ and $\omega_2$ be circles in the Euclidean plane with distinct centers $O_1 \ne O_2$ and distinct radii $r_1 \ne r_2$, both positive. For a point $Z$ and a real number $k \notin \{0, 1\}$ let $h_{Z,k}(X) = Z + k(X - Z)$ be the homothety with center $Z$ and ratio $k$. Put

$$E = \frac{r_2 O_1 - r_1 O_2}{r_2 - r_1}, \qquad I = \frac{r_2 O_1 + r_1 O_2}{r_1 + r_2}.$$

Then $h_{Z,k}$ maps $\omega_1$ onto $\omega_2$ if and only if $(Z, k) = (E, r_2/r_1)$ or $(Z, k) = (I, -r_2/r_1)$. Moreover, every line tangent to both $\omega_1$ and $\omega_2$ passes through $E$ or through $I$.

$E$ and $I$ are the external and internal centers of similitude: they divide $O_1 O_2$ externally and internally in the ratio $r_1 : r_2$. When $r_1 = r_2$ only $I$, the midpoint of $O_1 O_2$, remains, and the common external tangents are parallel to $O_1 O_2$. That a homothety maps a circle onto a circle is Mathlib's [`Metric.image_homothety_sphere`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Normed/Affine/AddTorsor.lean#L168 "Metric.image_homothety_sphere").

Proof sketch: $h_{Z,k}$ maps $\omega_1$ onto the circle with center $Z + k(O_1 - Z)$ and radius $|k| r_1$, so it maps $\omega_1$ onto $\omega_2$ exactly when $|k| = r_2/r_1$ and $Z + k(O_1 - Z) = O_2$. A common tangent line is not parallel to $O_1 O_2$, since $r_1 \ne r_2$, and the point where it meets $O_1 O_2$ divides $O_1 O_2$ in the ratio $r_1 : r_2$ by similar right triangles.

## Depends on

None among the pages; homotheties are defined in the statement.

## Proof depends on

None among the pages; the proof sketch above uses the image of a circle under a homothety, which Mathlib proves, and similar triangles.

## Related results

[Monge's theorem](../monge-s-theorem/monge-three-circles.md) is the collinearity of the external centers of three circles.

## Sources

- *Homothetic center*, Wikipedia, https://en.wikipedia.org/wiki/Homothetic_center, sections on the homothetic centers of two circles and on tangent lines.
- K. S. Kedlaya, *Geometry Unbound*, version of 17 January 2006, <https://kskedlaya.org/geometryunbound/gu-060118.pdf>, Section 3.2 (definition of homothety).
- R. A. Johnson, *Modern Geometry: An Elementary Treatise on the Geometry of the Triangle and the Circle*, Houghton Mifflin, 1929, §24, p. 18 (homothetic figures; congruent figures with homologous lines in the same direction have their center at infinity) and §25, pp. 18–19 (two circles are homothetic in two ways, about the external and internal centers of similitude dividing the line of centers externally and internally in the ratio of the radii; direct common tangents pass through the external center and transverse ones through the internal center).
