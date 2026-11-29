# Width, perimeter and taking the convex hull

A line projection of a filled Jordan region is an interval. Its width records only the two extreme heights. A point following the boundary must cover their separation in both directions and may spend additional length on detours. This comparison explains why convex boundaries have a perimeter formula and why enclosing an arbitrary closed traversal by its convex hull does not increase its length.

## Expansion

- For a nonempty compact plane set $K$, its width in direction $u\in S^1$ is $w_K(u)=\max_{x\in K}u\cdot x-\min_{x\in K}u\cdot x$. Passing to the convex hull preserves every width.
- For a continuous closed traversal $c$, the variation of $u\cdot c$ is at least $2w_{c([a,b])}(u)$: the two portions between a maximum and a minimum each account for at least one width.
- For a rectifiable Jordan boundary traversed once, enclosing the compact region $F$, its length is at least $\pi\mathbb E_u w_F(u)$, with equality precisely when $F$ is convex. The average uses uniform angular probability. A convex boundary sweeps the projection interval monotonically once each way; a nonconvex indentation gives extra variation for an open set of directions.
- A convex polygon contained in a compact Jordan region has perimeter no greater than the length of the enclosing Jordan boundary. The comparison extends to any compact convex body contained there, by inscribing polygons in its boundary; in particular an enclosing square gives finiteness of the convex perimeter.
- For compact convex plane bodies (compact convex sets with interior), perimeter equals $\pi$ times mean width. Inclusion therefore orders their perimeters; inclusion of arbitrary Jordan regions does not have this consequence.
- If $H$ is the convex hull of the trace of any continuous closed plane path and $H$ has interior, the perimeter of $H$ is at most the length travelled. The width comparison needs neither simplicity nor agreement between the visiting order on the path and the cyclic order of the extreme points of $H$.

## Depends on

- [Length seen from a random direction](directional-variation.md)
- [Compactness of the convex hull in finite dimension](../../convex-geometry/straszewicz-s-theorem/convex-hull-of-compact.md)

## Sources

- Anton Petrunin and Sergio Zamora Barrera, [*What is differential geometry?: curves and surfaces*, v7](https://arxiv.org/pdf/2012.11814v7), §2E, Proposition 2.13 through Exercise 2.16, pp. 20–21; §2F, Exercise 2.18, p. 23; solutions to 2.16 and 2.18, p. 187.
