# The tangents at two vertices meet on the symmedian from the third

Let $A$, $B$, $C$ be affinely independent points of a two-dimensional real Euclidean affine space, so that $ABC$ is a nondegenerate triangle. Write $|XY|$ for the distance between points $X$ and $Y$, $\angle XYZ \in [0, \pi]$ for the unoriented angle at $Y$ between distinct points $X \ne Y \ne Z$, and $a = |BC|$, $b = |CA|$, $c = |AB|$ for the side lengths. The internal bisector of the angle at $A$ is the line through $A$ and the point $A + (B - A)/c + (C - A)/b$; the reflection of a line through $A$ in it is again a line through $A$, and it exchanges the rays from $A$ through $B$ and through $C$. Let $\Gamma$ be the circumcircle, $M$ the midpoint of $BC$, and call the reflection of the median $AM$ in the internal bisector of the angle at $A$ the $A$-symmedian. Suppose that $\angle BAC \ne \pi/2$. Then the tangent lines to $\Gamma$ at $B$ and at $C$ meet in a single point $T$, and the line $AT$ is the $A$-symmedian.

The hypothesis on the angle at $A$ is needed: the two tangents are parallel exactly when $BC$ is a diameter of $\Gamma$, that is, when $\angle BAC = \pi/2$, and then there is no point $T$.

## Proof sketch

The first proof in the Wikipedia *Symmedian* article reflects $AT$ in the bisector, lets it meet $BC$ at $M'$, and shows $|BM'| = |M'C|$ with the law of sines in the triangles around $AT$ and $AM'$, using $|TB| = |TC|$ and the tangent–chord angles at $B$ and $C$. The law of sines and the tangent–chord angle theorem are Mathlib results, the latter in oriented form, listed in the [triangle geometry reading guide](../reading-guide.md).

## Expansion

Statement prerequisites:

None among the graph's pages: the statement uses only the circumcircle and its tangent lines, which it names, and the median and reflection in the internal bisector, which it defines.

Proof prerequisites:

None among the graph's pages; the proof sketch above names the classical facts and the Mathlib results the proof uses.

## Sources

- Roger A. Johnson, *Modern Geometry: An Elementary Treatise on the Geometry of the Triangle and the Circle*, Houghton Mifflin, Boston, 1929, §344 and §347, pp. 214–215, https://archive.org/details/bwb_P9-AFM-481.
- Paul Yiu, *Introduction to the Geometry of the Triangle*, lecture notes, Florida Atlantic University, version 13.0411, April 2013, §4.5.1, pp. 54–55, https://web.archive.org/web/20230418101349/http://math.fau.edu/Yiu/YIUIntroductionToTriangleGeometry130411.pdf.
- Yufei Zhao, *Lemmas in Euclidean Geometry*, IMO training notes, 2007, Lemma 1 (construction of the symmedian), https://yufeizhao.com/olympiad/geolemmas.pdf.
- Wikipedia, *Symmedian*, revision 1343648368, section on the construction of the symmedian, https://en.wikipedia.org/w/index.php?title=Symmedian&oldid=1343648368.
