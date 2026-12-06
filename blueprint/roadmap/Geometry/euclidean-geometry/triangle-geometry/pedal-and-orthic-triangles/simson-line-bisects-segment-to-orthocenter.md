# The Simson line bisects the segment to the orthocenter

Let $A$, $B$, $C$ be affinely independent points of a two-dimensional real Euclidean affine space, so that $ABC$ is a nondegenerate triangle. Write $|XY|$ for the distance between points $X$ and $Y$, $\angle XYZ \in [0, \pi]$ for the unoriented angle at $Y$ between distinct points $X \ne Y \ne Z$, and $a = |BC|$, $b = |CA|$, $c = |AB|$ for the side lengths. Let $\Gamma$ be the circumcircle and $H$ the orthocenter, the common point of the three altitudes. For a point $P$ of $\Gamma$, let $X$, $Y$, $Z$ be the orthogonal projections of $P$ to the lines $BC$, $CA$ and $AB$. Then $X$, $Y$, $Z$ and the midpoint $(P + H)/2$ of the segment $PH$ lie on one line, the Simson line of $P$, and $(P + H)/2$ lies on the nine-point circle of the triangle.

When $P$ is a vertex, say $P = A$, the line is the altitude from $A$, which contains $H$, and the midpoint of $AH$ is the Euler point of $A$, one of the nine-point circle's points on that altitude. That the midpoint lies on the nine-point circle holds for every point of $\Gamma$: the homothety with center $H$ and ratio $1/2$ maps $\Gamma$ to the nine-point circle.

## Proof sketch

The Simson–Wallace theorem makes $X$, $Y$, $Z$ collinear; they are never all equal, so they span a unique line. That the line passes through the midpoint of $PH$ uses that the reflections of the orthocenter in the side lines lie on the circumcircle; the nine-point circle part uses its center and radius. Both are Mathlib results listed in the [triangle geometry reading guide](../reading-guide.md).

## Depends on

None among the graph's pages: the statement uses only the circumcircle and the nine-point circle, which it names, and the orthocenter and the orthogonal projections to the side lines, which it defines.

## Proof depends on

- [Simson–Wallace theorem](simson-line.md)

## Sources

- Roger A. Johnson, *Modern Geometry: An Elementary Treatise on the Geometry of the Triangle and the Circle*, Houghton Mifflin, Boston, 1929, §327, p. 207, https://archive.org/details/bwb_P9-AFM-481.
- Paul Yiu, *Introduction to the Geometry of the Triangle*, lecture notes, Florida Atlantic University, version 13.0411, April 2013, §5.3, Exercise 2, p. 67, https://web.archive.org/web/20230418101349/http://math.fau.edu/Yiu/YIUIntroductionToTriangleGeometry130411.pdf.
- Wikipedia, *Simson line*, revision 1371079326, section on properties, https://en.wikipedia.org/w/index.php?title=Simson_line&oldid=1371079326.
