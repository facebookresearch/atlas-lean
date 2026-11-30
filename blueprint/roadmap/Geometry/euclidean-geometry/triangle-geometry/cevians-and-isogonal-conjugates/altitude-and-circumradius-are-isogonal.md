# The altitude and the circumradius from a vertex are isogonal

Let $A$, $B$, $C$ be affinely independent points of a two-dimensional real Euclidean affine space, so that $ABC$ is a nondegenerate triangle. Write $|XY|$ for the distance between points $X$ and $Y$, $\angle XYZ \in [0, \pi]$ for the unoriented angle at $Y$ between distinct points $X \ne Y \ne Z$, and $a = |BC|$, $b = |CA|$, $c = |AB|$ for the side lengths. The internal bisector of the angle at $A$ is the line through $A$ and the point $A + (B - A)/c + (C - A)/b$; the reflection of a line through $A$ in it is again a line through $A$, and it exchanges the rays from $A$ through $B$ and through $C$. Let $O$ be the circumcenter of the triangle, the point equidistant from $A$, $B$ and $C$ in their plane, and let $H_A$ be the foot of the perpendicular from $A$ to the line $BC$. Then the reflection of the line $AH_A$ in the internal bisector of the angle at $A$ is the line $AO$. Moreover, when $H_A \ne B$,

$$
\angle B A H_A = \angle O A C.
$$

The statement holds for every nondegenerate triangle. When the angle at $B$ is right, $H_A = B$ and $O$ is the midpoint of $AC$; when the angle at $A$ is right, $O$ is the midpoint of $BC$. When the triangle is acute, so that its orthocenter $H$ is interior, applying the statement at the three vertices shows that $H$ and $O$ are isogonal conjugates, in the sense of [the isogonal conjugate of an interior point](isogonal-conjugate.md).

## Proof sketch

Zhao states the result without proof; Johnson derives it from the angles at the circumcenter, with the same case split for an obtuse angle (§§252–253). The argument is an angle chase. Write $\beta = \angle ABC$. The central angle $\angle AOC$ is $2\beta$ when $\beta \le \pi/2$ and $2\pi - 2\beta$ otherwise, so the isosceles triangle $AOC$ has base angle $\angle OAC = |\pi/2 - \beta|$; when $H_A \ne B$ the right triangle $ABH_A$ has angle $\beta$ or $\pi - \beta$ at $B$, as $\beta$ is acute or obtuse, which gives $\angle BAH_A = |\pi/2 - \beta|$ as well; checking on which side of the lines $AB$ and $AC$ the points $H_A$ and $O$ lie shows that the reflection in the bisector maps the line $AH_A$ to the line $AO$. The central angle theorem (both cases), the angle sum and the isosceles base angles are Mathlib results listed in the [triangle geometry reading guide](../reading-guide.md).

## Depends on

None among the graph's pages: the statement uses only the circumcenter, the foot of an altitude and reflection in the internal bisector, defined in its opening.

## Proof depends on

None among the graph's pages; the proof sketch above names the classical facts and the Mathlib results the proof uses.

## Sources

- Roger A. Johnson, *Modern Geometry: An Elementary Treatise on the Geometry of the Triangle and the Circle*, Houghton Mifflin, Boston, 1929, §252 and §253 a, pp. 162–163, https://archive.org/details/bwb_P9-AFM-481.
- Paul Yiu, *Introduction to the Geometry of the Triangle*, lecture notes, Florida Atlantic University, version 13.0411, April 2013, §5.1.1, Example 3, p. 62, https://web.archive.org/web/20230418101349/http://math.fau.edu/Yiu/YIUIntroductionToTriangleGeometry130411.pdf.
- Wikipedia, *Isogonal conjugate*, revision 1358482870, https://en.wikipedia.org/w/index.php?title=Isogonal_conjugate&oldid=1358482870.
- Yufei Zhao, *Lemmas in Euclidean Geometry*, IMO training notes, 2007, Lemma 10 (O and H are isogonal conjugates), https://yufeizhao.com/olympiad/geolemmas.pdf.
