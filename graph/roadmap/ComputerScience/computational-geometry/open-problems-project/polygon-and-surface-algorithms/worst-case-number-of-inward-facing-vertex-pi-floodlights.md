# Inward-facing half-plane lights at polygon vertices

**Question as posed (TOPP 23).** For a simple polygon $P$ with $n$ vertices, put at most one [inward-facing vertex $\pi$-floodlight](inward-facing-vertex-pi-floodlights.md) at each vertex.
What is the least $f(n)$ such that every simple polygon with $n$ vertices is illuminated by some such family of at most $f(n)$ floodlights, and in particular what is
the asymptotic fraction $f(n)/n$?

**Status (TOPP, entry revision of 26 December 2026).** The question is open. The known bounds are

$$\frac{9}{14}\,n - O(1) \le f(n) \le \frac{2}{3}\,n - 1,$$

from [polygons that need nine fourteenths of their vertices](polygons-needing-nine-fourteenths-of-their-vertices-as-floodlights.md) and from
[edge-aligned floodlights at two thirds of the vertices](edge-aligned-pi-floodlights-at-two-thirds-of-the-vertices.md).

Related Atlas material: [Chvátal's art gallery theorem](../../polygons-and-triangulations/chvatal-s-art-gallery-theorem.md).

## Depends on

- [Simple polygons](../../polygons-and-triangulations/simple-polygons.md)
- [Inward-facing vertex π-floodlights](inward-facing-vertex-pi-floodlights.md)

## Sources

- [The Open Problems Project, problem 23](https://topp.openproblem.net/p23), entry revision of 26 December 2026: Statement, Status and Partial and Related Results.
- B. Speckmann and C. D. Tóth, [*Allocating vertex $\pi$-guards in simple polygons via pseudo-triangulations*](https://doi.org/10.1007/s00454-004-1091-9), Discrete & Computational Geometry 33(2) (2005), 345–364 (not read; unverified).
