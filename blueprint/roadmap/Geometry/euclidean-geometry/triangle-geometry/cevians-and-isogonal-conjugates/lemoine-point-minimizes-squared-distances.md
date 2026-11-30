# The symmedian point minimizes the sum of squared distances to the side lines

Let $A$, $B$, $C$ be affinely independent points of a two-dimensional real Euclidean affine space, so that $ABC$ is a nondegenerate triangle. Write $|XY|$ for the distance between points $X$ and $Y$, $\angle XYZ \in [0, \pi]$ for the unoriented angle at $Y$ between distinct points $X \ne Y \ne Z$, and $a = |BC|$, $b = |CA|$, $c = |AB|$ for the side lengths. The internal bisector of the angle at $A$ is the line through $A$ and the point $A + (B - A)/c + (C - A)/b$; the reflection of a line through $A$ in it is again a line through $A$, and it exchanges the rays from $A$ through $B$ and through $C$. For each vertex, the symmedian from that vertex is the reflection of the median from it (the line through it and the midpoint of the opposite side) in the internal bisector of the angle there. For a point $X$ of the plane write $d(X, \ell)$ for its distance to a line $\ell$, and let

$$
f(X) = d(X, BC)^2 + d(X, CA)^2 + d(X, AB)^2.
$$

Then $f$ has exactly one minimizer $K$ over the plane, $f(K) < f(X)$ for every point $X \ne K$, and $K$ lies on each of the three symmedians: the minimizer is the symmedian point.

The minimization is over the whole plane, not only over the triangle.

## Proof sketch

The signed distances $(x, y, z)$ of a point to the three side lines, positive towards the triangle, satisfy $a x + b y + c z = 2\Delta$, where $\Delta$ is the area, and the map from the plane to this plane of triples is an affine bijection. The minimum of $x^2 + y^2 + z^2$ on that plane is attained exactly at the multiple of $(a, b, c)$, whose point is interior and has distances proportional to the sides.

## Depends on

None among the graph's pages: the statement uses only distances to lines, medians, internal bisectors and reflections, defined in its opening.

## Proof depends on

- [The distances from the symmedian point to the sides are proportional to the sides](symmedian-point-distances-proportional-to-sides.md)

## Sources

- Roger A. Johnson, *Modern Geometry: An Elementary Treatise on the Geometry of the Triangle and the Circle*, Houghton Mifflin, Boston, 1929, §349, pp. 216–217, https://archive.org/details/bwb_P9-AFM-481.
- Wikipedia, *Lemoine point*, revision 1300801495, section on construction, https://en.wikipedia.org/w/index.php?title=Lemoine_point&oldid=1300801495.
