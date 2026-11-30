# Fagnano's problem

Let $A$, $B$, $C$ be affinely independent points of a two-dimensional real Euclidean affine space, so that $ABC$ is a nondegenerate triangle. Write $|XY|$ for the distance between points $X$ and $Y$, $\angle XYZ \in [0, \pi]$ for the unoriented angle at $Y$ between distinct points $X \ne Y \ne Z$, and $a = |BC|$, $b = |CA|$, $c = |AB|$ for the side lengths. Suppose that all three angles of the triangle are less than $\pi/2$. Let $D$, $E$, $F$ be the feet of the altitudes from $A$, $B$, $C$, the orthogonal projections of each vertex to the line through the other two. Then for all points $X$ of the segment $BC$, $Y$ of the segment $CA$ and $Z$ of the segment $AB$,

$$
|DE| + |EF| + |FD| \le |XY| + |YZ| + |ZX|.
$$

So among all triangles inscribed in an acute triangle, with one vertex on each side, the orthic triangle has the least perimeter. The segments are closed, so degenerate inscribed triangles with a vertex at a corner are allowed; the inequality covers them too. The hypothesis cannot be dropped. For an obtuse angle at $A$ the feet from $B$ and $C$ leave the closed sides, and the inequality fails: $X = D$, $Y = Z = A$ gives the perimeter $2|AD|$, which is smaller than that of $DEF$ (for $\angle BAC = 2\pi/3$ and $b = c = 1$ it is $1$, against $3\sqrt{3}/2$). For a right angle at $A$ one has $E = F = A$; the degenerate triple $D$, $A$, $A$ is then admissible and the inequality still holds, both sides being $2|AD|$ at the minimum, since every inscribed perimeter is at least $2|AX| \sin \angle BAC \ge 2|AD|$ by the reflection argument.

## Proof sketch

Fejér's reflection proof reflects $X$ in the lines $AB$ and $AC$. The broken line from the reflection in $AC$ through $Y$ and $Z$ to the reflection in $AB$ has length $|XY| + |YZ| + |ZX|$. Its endpoints are $2|AX|\sin\angle BAC \ge 2|AD|\sin\angle BAC$ apart, since $D$ is the nearest point of the line $BC$ to $A$. For $X = D$, $Y = E$ and $Z = F$, the bisector property makes the unfolded path straight, so this lower bound is the perimeter of the orthic triangle.

## Depends on

None among the graph's pages: the statement uses only the feet of the altitudes and segments of the sides, defined in its opening.

## Proof depends on

- [The orthocenter of an acute triangle is the incenter of its orthic triangle](orthocenter-is-incenter-of-orthic-triangle.md)

## Sources

- Wikipedia, *Fagnano's problem*, revision 1369812966, https://en.wikipedia.org/w/index.php?title=Fagnano%27s_problem&oldid=1369812966.
- Wikipedia, *Orthocenter*, revision 1368357951, section on the orthic triangle, https://en.wikipedia.org/w/index.php?title=Orthocenter&oldid=1368357951.
