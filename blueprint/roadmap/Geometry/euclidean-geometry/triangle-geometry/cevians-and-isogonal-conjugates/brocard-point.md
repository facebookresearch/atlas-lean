# Brocard point and Brocard angle

Let $A$, $B$, $C$ be affinely independent points of a two-dimensional real Euclidean affine space, so that $ABC$ is a nondegenerate triangle. Write $|XY|$ for the distance between points $X$ and $Y$, $\angle XYZ \in [0, \pi]$ for the unoriented angle at $Y$ between distinct points $X \ne Y \ne Z$, and $a = |BC|$, $b = |CA|$, $c = |AB|$ for the side lengths. Then there is exactly one point $P$ of the interior of the triangle with

$$
\angle PAB = \angle PBC = \angle PCA,
$$

the first Brocard point of $ABC$ for this ordering of the vertices. Writing $\omega$ for the common value, the Brocard angle, and $\alpha = \angle CAB$, $\beta = \angle ABC$, $\gamma = \angle BCA$,

$$
\cot \omega = \cot \alpha + \cot \beta + \cot \gamma.
$$

The source labels the vertices counterclockwise; with unoriented angles and an interior point the condition is invariant under reflection, so the statement holds for either orientation. Applied to the ordering $A$, $C$, $B$ it gives the second Brocard point, with $\angle QAC = \angle QCB = \angle QBA$, and the same angle $\omega$, since the right-hand side of the formula is symmetric. For an equilateral triangle both Brocard points are the center and $\omega = \pi/6$.

## Proof sketch

The source asserts that three circles, each through two vertices and tangent to a side at one of them, meet in $P$, and states the formula for $\cot \omega$; it proves neither, nor the uniqueness. The standard argument identifies the common point by the tangent–chord angle theorem and derives the formula from the laws of sines and cosines in the triangles $PAB$, $PBC$, $PCA$; these are Mathlib results, the tangent–chord theorem in oriented form, listed in the [triangle geometry reading guide](../reading-guide.md).

## Depends on

None among the graph's pages: the statement uses only the triangle, its interior and unoriented angles, defined in its opening.

## Proof depends on

None among the graph's pages; the proof sketch above names the classical facts and the Mathlib results the proof uses.

## Sources

- Wikipedia, *Brocard points*, revision 1320682382, section on the definition, https://en.wikipedia.org/w/index.php?title=Brocard_points&oldid=1320682382.
