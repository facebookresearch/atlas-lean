# The exterior pseudotriangle of a convex hull

Let $S$ be a finite set of at least three planar points, $K=\operatorname{conv}(S)$, and $x$ a point outside $K$. Assume no three points of $S\cup\{x\}$ are collinear. A point $y$ of the boundary of $K$ is visible from $x$ if the open segment from $x$ to $y$ misses $K$.

The visible points form a nonempty chain $C$ of whole hull sides. Its two distinct ends $a,b$ are the contact points of the two supporting lines of $K$ through $x$. The chain $C$ together with $[x,a]$ and $[x,b]$ bounds a pseudotriangle $P$ with corners $x,a,b$. All intermediate vertices of $C$ have angles greater than $\pi$ in $P$.

With its boundary included, $P$ satisfies

$$
P\cap K=C,\qquad P\cup K=\operatorname{conv}(S\cup\{x\}).
$$

The two segments from $x$ are sides of the enlarged hull. When $C$ is one side, $P$ is a triangle.

## Depends on

- [Convex hull of a finite planar point set](../convex-hull-algorithms/convex-hull-of-a-finite-planar-point-set.md)
- [Pseudotriangulations of a planar point set](pseudotriangulations-of-a-planar-point-set.md)

## Proof depends on

- [Jordan curve theorem for polygons](jordan-curve-theorem-for-polygons.md)

## Expansion

Order the rays from $x$ that meet the hull. Identify their first intersections, the two extreme rays and the polygonal region swept out up to first contact. Distinguish the angles at the two contacts from those at internal vertices of the chain.

## Related topics

- [Tangents from an external point to a convex polygon](../convex-hull-algorithms/tangents-from-an-external-point-to-a-convex-polygon.md)

## Sources

Derived here from convexity and the definition of a pseudotriangle.
