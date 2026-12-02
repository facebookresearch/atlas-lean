# Fagnano's problem

Let $A$, $B$, $C$ be affinely independent points of a two-dimensional real Euclidean affine space, so that $ABC$ is a nondegenerate triangle. Write $|XY|$ for the distance between points $X$ and $Y$, $\angle XYZ \in [0, \pi]$ for the unoriented angle at $Y$ between distinct points $X \ne Y \ne Z$, and $a = |BC|$, $b = |CA|$, $c = |AB|$ for the side lengths. Suppose that all three angles of the triangle are less than $\pi/2$. Let $D$, $E$, $F$ be the feet of the altitudes from $A$, $B$, $C$, the orthogonal projections of each vertex to the line through the other two. Then for all points $X$ of the segment $BC$, $Y$ of the segment $CA$ and $Z$ of the segment $AB$,

$$
|DE| + |EF| + |FD| \le |XY| + |YZ| + |ZX|.
$$

So among all triangles inscribed in an acute triangle, with one vertex on each side, the orthic triangle has the least perimeter. The segments are closed, so degenerate inscribed triangles with a vertex at a corner are allowed; the inequality covers them too. For a right or obtuse angle at $A$, Johnson notes that the degenerate triangle with vertices $D$, $A$, $A$, the pedal triangle of $A$, has a smaller perimeter than any inscribed triangle with vertices inside the sides (§264). For a right angle at $A$ that triangle is the orthic triangle, since $E = F = A$; for an obtuse angle the feet from $B$ and $C$ leave the closed sides, so the orthic triangle is not inscribed.

## Proof sketch

A reflection proof reflects $X$ in the lines $AB$ and $AC$. The broken line from the reflection in $AC$ through $Y$ and $Z$ to the reflection in $AB$ has length $|XY| + |YZ| + |ZX|$. Its endpoints are $2|AX|\sin\angle BAC \ge 2|AD|\sin\angle BAC$ apart, since $D$ is the nearest point of the line $BC$ to $A$. For $X = D$, $Y = E$ and $Z = F$, the bisector property makes the unfolded path straight, so this lower bound is the perimeter of the orthic triangle.

## Depends on

None among the graph's pages: the statement uses only the feet of the altitudes and segments of the sides, defined in its opening.

## Proof depends on

- [The orthocenter of an acute triangle is the incenter of its orthic triangle](orthocenter-is-incenter-of-orthic-triangle.md)

## Sources

- Roger A. Johnson, *Modern Geometry: An Elementary Treatise on the Geometry of the Triangle and the Circle*, Houghton Mifflin, Boston, 1929, §264, pp. 168–169, https://archive.org/details/bwb_P9-AFM-481.
- Kiran S. Kedlaya, *Geometry Unbound*, version of 17 January 2006, §9.1, p. 71, https://kskedlaya.org/geometryunbound/gu-060118.pdf.
- Wikipedia, *Fagnano's problem*, revision 1369812966, https://en.wikipedia.org/w/index.php?title=Fagnano%27s_problem&oldid=1369812966.
- Wikipedia, *Orthocenter*, revision 1368357951, section on the orthic triangle, https://en.wikipedia.org/w/index.php?title=Orthocenter&oldid=1368357951.
