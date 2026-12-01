# Tangent lengths of the incircle

Let $A$, $B$, $C$ be affinely independent points of a two-dimensional real Euclidean affine space, so that $ABC$ is a nondegenerate triangle. Write $|XY|$ for the distance between points $X$ and $Y$, $\angle XYZ \in [0, \pi]$ for the unoriented angle at $Y$ between distinct points $X \ne Y \ne Z$, and $a = |BC|$, $b = |CA|$, $c = |AB|$ for the side lengths. Let $s = (a + b + c)/2$ be the semiperimeter. The incircle is the circle tangent to the three side lines whose center $I$, the incenter, lies in the interior of the triangle; let it touch the lines $BC$, $CA$, $AB$ at $T_A$, $T_B$, $T_C$ respectively. Then

$$
|AT_B| = |AT_C| = s - a, \qquad |BT_C| = |BT_A| = s - b, \qquad |CT_A| = |CT_B| = s - c.
$$

Each touch point lies strictly between the two vertices on its side, and the three tangent lengths $s - a$, $s - b$, $s - c$ are positive by the strict triangle inequality.

## Proof sketch

The two tangent segments from a vertex to the incircle are equal (Mathlib, listed in the [triangle geometry reading guide](../reading-guide.md)). Writing $x$, $y$, $z$ for the tangent lengths from $A$, $B$, $C$, the sides give $y + z = a$, $z + x = b$, $x + y = c$.

## Depends on

None among the graph's pages: the statement uses only the incircle and its touch points, defined in its opening.

## Proof depends on

None among the graph's pages; the proof sketch above names the classical facts and the Mathlib results the proof uses.

## Sources

- Paul Yiu, *Introduction to the Geometry of the Triangle*, lecture notes, Florida Atlantic University, version 13.0411, April 2013, §1.2.2, p. 5, https://web.archive.org/web/20230418101349/http://math.fau.edu/Yiu/YIUIntroductionToTriangleGeometry130411.pdf.
- Kiran S. Kedlaya, *Geometry Unbound*, version of 17 January 2006, Fact 7.2.1, p. 56, https://kskedlaya.org/geometryunbound/gu-060118.pdf.
- Roger A. Johnson, *Modern Geometry: An Elementary Treatise on the Geometry of the Triangle and the Circle*, Houghton Mifflin, Boston, 1929, §290, p. 184, https://archive.org/details/bwb_P9-AFM-481.
- Wikipedia, *Incircle and excircles*, revision 1373073045, subsection Distances between vertex and nearest touchpoints, https://en.wikipedia.org/w/index.php?title=Incircle_and_excircles&oldid=1373073045.
