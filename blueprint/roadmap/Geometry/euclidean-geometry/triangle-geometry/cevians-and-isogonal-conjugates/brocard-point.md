# Brocard point and Brocard angle

Let $A$, $B$, $C$ be affinely independent points of a two-dimensional real Euclidean affine space, so that $ABC$ is a nondegenerate triangle. Write $|XY|$ for the distance between points $X$ and $Y$, $\angle XYZ \in [0, \pi]$ for the unoriented angle at $Y$ between distinct points $X \ne Y \ne Z$, and $a = |BC|$, $b = |CA|$, $c = |AB|$ for the side lengths. Then there is exactly one point $P$ of the interior of the triangle with

$$
\angle PAB = \angle PBC = \angle PCA,
$$

the first Brocard point of $ABC$ for this ordering of the vertices. Writing $\omega$ for the common value, the Brocard angle, and $\alpha = \angle CAB$, $\beta = \angle ABC$, $\gamma = \angle BCA$,

$$
\cot \omega = \cot \alpha + \cot \beta + \cot \gamma.
$$

The Wikipedia article labels the vertices counterclockwise; with unoriented angles and an interior point the condition is invariant under reflection, so the statement holds for either orientation. Applied to the ordering $A$, $C$, $B$ it gives the second Brocard point, with $\angle QAC = \angle QCB = \angle QBA$, and the same angle $\omega$, since the right-hand side of the formula is symmetric. For an equilateral triangle both Brocard points are the center and $\omega = \pi/6$.

## Proof sketch

Johnson proves existence and uniqueness by showing that such a point lies on three circles, each through two vertices and tangent to a side at one of them, which meet in a single interior point (§433), and derives the formula for $\cot \omega$ from the feet of the perpendiculars to a side (§434). The tangent–chord angle theorem behind the first step is a Mathlib result, in oriented form, listed in the [triangle geometry reading guide](../reading-guide.md).

## Expansion

Statement prerequisites:

None among the graph's pages: the statement uses only the triangle and unoriented angles, which it defines, and the interior of the triangle, which it names.

Proof prerequisites:

None among the graph's pages; the proof sketch above names the classical facts and the Mathlib results the proof uses.

## Sources

- Roger A. Johnson, *Modern Geometry: An Elementary Treatise on the Geometry of the Triangle and the Circle*, Houghton Mifflin, Boston, 1929, §§433–434, pp. 264–266, https://archive.org/details/bwb_P9-AFM-481.
- Kiran S. Kedlaya, *Geometry Unbound*, version of 17 January 2006, §7.6, Fact 7.6.1, p. 61, https://kskedlaya.org/geometryunbound/gu-060118.pdf.
- Wikipedia, *Brocard points*, revision 1320682382, section on the definition, https://en.wikipedia.org/w/index.php?title=Brocard_points&oldid=1320682382.
