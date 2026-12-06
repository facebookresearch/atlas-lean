# Tangent lengths of an excircle

Let $A$, $B$, $C$ be affinely independent points of a two-dimensional real Euclidean affine space, so that $ABC$ is a nondegenerate triangle. Write $|XY|$ for the distance between points $X$ and $Y$, $\angle XYZ \in [0, \pi]$ for the unoriented angle at $Y$ between distinct points $X \ne Y \ne Z$, and $a = |BC|$, $b = |CA|$, $c = |AB|$ for the side lengths. Let $s = (a + b + c)/2$ be the semiperimeter. The excircle opposite $A$ is the circle tangent to the three side lines whose center lies on the internal bisector of the angle at $A$ and on the other side of the line $BC$ from $A$; let it touch the line $BC$ at $E_A$. Then $E_A$ lies strictly between $B$ and $C$, and

$$
|AB| + |BE_A| = |AC| + |CE_A| = s, \qquad \text{that is,} \qquad |BE_A| = s - c, \quad |CE_A| = s - b.
$$

Consequently the excircle touches the lines $AB$ and $AC$ at the points $X$ beyond $B$ on the ray from $A$ through $B$ and $Y$ beyond $C$ on the ray from $A$ through $C$ with

$$
|AX| = |AY| = s,
$$

since $|BX| = |BE_A|$ and $|CY| = |CE_A|$ (equal tangent segments). The same holds for the excircles opposite $B$ and $C$ with the letters permuted. Comparing with the incircle, $|BE_A| = |CT_A|$ for the incircle's touch point $T_A$ on $BC$: the two touch points on $BC$ are symmetric about its midpoint.

## Proof sketch

The two tangent segments from a point to the excircle are equal (Mathlib, listed in the [triangle geometry reading guide](../reading-guide.md)). The tangent segments from $A$ therefore have total length $|AB| + |BE_A| + |E_A C| + |CA| = 2s$ and are equal, so each is $s$, which gives $|BE_A| = s - c$ and $|CE_A| = s - b$. The incircle's tangent lengths give $|CT_A| = s - c$, hence $|BE_A| = |CT_A|$.

## Depends on

None among the graph's pages: the statement uses the excircle opposite $A$ and its touch points, defined in its opening, and the touch point $T_A$ of the incircle with $BC$, which needs only the incircle, a Mathlib notion.

## Proof depends on

- [Tangent lengths of the incircle](incircle-tangent-lengths.md)

## Sources

- Kiran S. Kedlaya, *Geometry Unbound*, version of 17 January 2006, Fact 7.2.1, p. 56, https://kskedlaya.org/geometryunbound/gu-060118.pdf.
- Roger A. Johnson, *Modern Geometry: An Elementary Treatise on the Geometry of the Triangle and the Circle*, Houghton Mifflin, Boston, 1929, §290, p. 184, https://archive.org/details/bwb_P9-AFM-481.
- Paul Yiu, *Introduction to the Geometry of the Triangle*, lecture notes, Florida Atlantic University, version 13.0411, April 2013, §3.2.2, p. 30, https://web.archive.org/web/20230418101349/http://math.fau.edu/Yiu/YIUIntroductionToTriangleGeometry130411.pdf.
- Wikipedia, *Incircle and excircles*, revision 1373073045, section on the Nagel triangle and Nagel point (the splitting identity), https://en.wikipedia.org/w/index.php?title=Incircle_and_excircles&oldid=1373073045.
- Wikipedia, *Nagel point*, revision 1338623414, section on the construction, https://en.wikipedia.org/w/index.php?title=Nagel_point&oldid=1338623414.
