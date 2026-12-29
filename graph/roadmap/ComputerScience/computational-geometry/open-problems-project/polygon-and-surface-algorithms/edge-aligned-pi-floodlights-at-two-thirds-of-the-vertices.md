# Edge-aligned inward-facing π-floodlights at two thirds of the vertices suffice

Let $P$ be a simple polygon with $n$ vertices, $c$ of them convex (interior angle at most $\pi$). Then $P$ is illuminated by at most $\lfloor (2n - c)/3 \rfloor$ edge-aligned
[inward-facing vertex $\pi$-floodlights](inward-facing-vertex-pi-floodlights.md), at most one at each vertex. Since $c \ge 3$, this number is at most $\lfloor 2n/3 \rfloor - 1$.

Edge-aligned floodlights are inward-facing, so the same number of inward-facing floodlights suffices.

## Expansion

- Source check: compare the statement with the theorem of Speckmann and Tóth, recording the theorem number: the hypotheses on the polygon, whether a vertex with interior angle exactly $\pi$ counts as convex in $c$, that each vertex carries at most one floodlight, that every floodlight is edge-aligned, and the exact value of the bound.
- This node is still to be broken down. A good expansion states and links the steps of the source, which work through pseudo-triangulations of the polygon.

## Depends on

- [Inward-facing vertex π-floodlights](inward-facing-vertex-pi-floodlights.md)

## Proof depends on

- [Triangulation theorem for simple polygons](../../polygons-and-triangulations/triangulation-theorem-for-simple-polygons.md), used only for $c \ge 3$, through the sum $(n-2)\pi$ of the interior angles.

The steps of the bound in terms of $c$ are those named under Expansion.

## Sources

- B. Speckmann and C. D. Tóth, [*Allocating vertex $\pi$-guards in simple polygons via pseudo-triangulations*](https://doi.org/10.1007/s00454-004-1091-9), Discrete & Computational Geometry 33(2) (2005), 345–364 (not read; unverified).
- [The Open Problems Project, problem 23](https://topp.openproblem.net/p23), entry revision of 26 December 2026: Partial and Related Results, which reports this bound.
