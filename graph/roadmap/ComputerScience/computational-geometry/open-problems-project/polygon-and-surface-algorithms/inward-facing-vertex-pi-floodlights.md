# Inward-facing vertex π-floodlights

Let $P$ be a [simple polygon](../../polygons-and-triangulations/simple-polygons.md), regarded as the closed region it bounds, and let $v$ be a vertex of $P$. A *vertex $\pi$-floodlight* at $v$ is a closed
half-plane $H$ whose boundary line passes through $v$. It *illuminates* a point $p \in P$ if $p \in H$ and the segment from $v$ to $p$ lies in $P$.

Call $v$ *reflex* if the interior angle of $P$ at $v$ is greater than $\pi$, and *convex* otherwise.

The floodlight is *inward-facing* if, for some disk $D$ centred at $v$:

- at a reflex vertex, $H \cap D \subseteq P$, so that the half-plane lies locally inside the polygon;
- at a convex vertex, $P \cap D \subseteq H$, so that the half-plane covers the whole interior angle.

When the interior angle is exactly $\pi$, both conditions select the same half-plane.

It is *edge-aligned* if, in addition, at a reflex vertex the boundary line of $H$ contains an edge of $P$ incident to $v$. A family of inward-facing floodlights,
at most one at each vertex, *illuminates* $P$ if every point of $P$ is illuminated by at least one of them.

A half-plane through $v$ with an arbitrary orientation is a different kind of light, which these conditions exclude.

## Depends on

- [Simple polygons](../../polygons-and-triangulations/simple-polygons.md)

## Proof depends on

None. This is a definition.

## Sources

- [The Open Problems Project, problem 23](https://topp.openproblem.net/p23), entry revision of 26 December 2026: the statement, with the definitions of inward-facing and edge-aligned floodlights.
