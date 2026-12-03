# Trigonometric form of Ceva's theorem

Let $A$, $B$, $C$ be affinely independent points of a two-dimensional real Euclidean affine space, so that $ABC$ is a nondegenerate triangle. Write $|XY|$ for the distance between points $X$ and $Y$, $\angle XYZ \in [0, \pi]$ for the unoriented angle at $Y$ between distinct points $X \ne Y \ne Z$, and $a = |BC|$, $b = |CA|$, $c = |AB|$ for the side lengths. Let $D$, $E$, $F$ be points strictly between $B$ and $C$, strictly between $C$ and $A$, and strictly between $A$ and $B$ respectively. Then the three segments $AD$, $BE$ and $CF$ pass through one common point if and only if

$$
\sin \angle ABE \cdot \sin \angle BCF \cdot \sin \angle CAD = \sin \angle CBE \cdot \sin \angle ACF \cdot \sin \angle BAD.
$$

All six angles lie strictly between $0$ and $\pi$, so every sine is positive and the identity may equally be written as a product of three quotients equal to $1$. Restricting $D$, $E$, $F$ to the open sides keeps the cevians inside the triangle; two such cevians from different vertices always meet, so no parallel case arises.

## Proof sketch

By the law of sines in the triangles $ABD$ and $ADC$, $|BD| / |DC| = (c \sin \angle BAD) / (b \sin \angle DAC)$, and similarly at $B$ and $C$; the product of the three ratios is therefore the quotient of the two sides of the displayed identity. Ceva's theorem and the law of sines are Mathlib results listed in the [triangle geometry reading guide](../reading-guide.md); the converse of Ceva's theorem gives the other direction. This route is the standard one; the Cut the Knot page argues with areas instead.

## Depends on

None among the graph's pages: the statement uses only points, segments and unoriented angles, defined in its opening.

## Proof depends on

- [Converse of Ceva's theorem](ceva-converse.md)

## Sources

- Kiran S. Kedlaya, *Geometry Unbound*, version of 17 January 2006, Fact 5.1.2, p. 42, https://kskedlaya.org/geometryunbound/gu-060118.pdf.
- Roger A. Johnson, *Modern Geometry: An Elementary Treatise on the Geometry of the Triangle and the Circle*, Houghton Mifflin, Boston, 1929, §216, p. 147, https://archive.org/details/bwb_P9-AFM-481.
- Alexander Bogomolny, *Trigonometric Form of Ceva's Theorem*, Cut the Knot, accessed 2026-11-30, https://www.cut-the-knot.org/triangle/TrigCeva.shtml.
