# The distances from the symmedian point to the sides are proportional to the sides

Let $A$, $B$, $C$ be affinely independent points of a two-dimensional real Euclidean affine space, so that $ABC$ is a nondegenerate triangle. Write $|XY|$ for the distance between points $X$ and $Y$, $\angle XYZ \in [0, \pi]$ for the unoriented angle at $Y$ between distinct points $X \ne Y \ne Z$, and $a = |BC|$, $b = |CA|$, $c = |AB|$ for the side lengths. The internal bisector of the angle at $A$ is the line through $A$ and the point $A + (B - A)/c + (C - A)/b$; the reflection of a line through $A$ in it is again a line through $A$, and it exchanges the rays from $A$ through $B$ and through $C$. For each vertex, the symmedian from that vertex is the reflection of the median from it (the line through it and the midpoint of the opposite side) in the internal bisector of the angle there. Write $d(X, \ell)$ for the distance from a point $X$ to a line $\ell$. Then there is exactly one point $K$ of the interior of the triangle with

$$
\frac{d(K, BC)}{a} = \frac{d(K, CA)}{b} = \frac{d(K, AB)}{c},
$$

and $K$ lies on each of the three symmedians. Its barycentric coordinates with respect to $A, B, C$ are $a^2 : b^2 : c^2$: with $S = a^2 + b^2 + c^2$,

$$
K = A + \frac{b^2}{S} (B - A) + \frac{c^2}{S} (C - A) .
$$

So $K$ is the symmedian point, and its trilinear coordinates, the ratio $d(K, BC) : d(K, CA) : d(K, AB)$, are $a : b : c$.

## Proof sketch

A point $M$ of the median from $A$ satisfies $c \, d(M, AB) = b \, d(M, AC)$, since the median halves the area and area is half a base times its height (Mathlib, listed in the [triangle geometry reading guide](../reading-guide.md)). Reflection in the bisector exchanges the lines $AB$ and $AC$ and preserves distances, so the points $X$ of the symmedian from $A$ satisfy $d(X, AB) / c = d(X, AC) / b$, and an interior point with this property lies on that symmedian. The interior points with the three distances in the ratio $a : b : c$ form a single point.

## Expansion

Statement prerequisites:

None among the graph's pages: the opening defines the symmedians, and the statement itself characterizes $K$ as their common point.

Proof prerequisites:

None among the graph's pages; the proof sketch above names the classical facts and the Mathlib results the proof uses.

## Sources

- Roger A. Johnson, *Modern Geometry: An Elementary Treatise on the Geometry of the Triangle and the Circle*, Houghton Mifflin, Boston, 1929, §342, p. 214, https://archive.org/details/bwb_P9-AFM-481.
- Wikipedia, *Lemoine point*, revision 1300801495, section on construction, https://en.wikipedia.org/w/index.php?title=Lemoine_point&oldid=1300801495.
