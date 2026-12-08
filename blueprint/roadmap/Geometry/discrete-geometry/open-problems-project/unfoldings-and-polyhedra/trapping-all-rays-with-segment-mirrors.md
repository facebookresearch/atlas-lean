# Trapping all rays with segment mirrors

[The Open Problems Project, problem 31](https://topp.openproblem.net/p31), asks: Is there a finite family of two-sided segment mirrors in the plane and a point source off the mirrors such that no ray from the source contains a point strictly outside the convex hull of the mirrors?

The mirrors reflect specularly only on their relative interiors, and they must be pairwise disjoint even as closed segments. The convex hull of the closed segments is the convex hull of their endpoints.

## Depends on

- [Convex hull of a finite planar point set](../../../../ComputerScience/computational-geometry/convex-hull-algorithms/convex-hull-of-a-finite-planar-point-set.md): the hull of the mirror endpoints gives the region in the question.
- [Reflection of a vector in a line](../../../euclidean-geometry/polygons/illumination-of-mirrored-rooms/reflect-in-line.md): the mirror's supporting line determines the reflected direction at an interior hit.

## Related result

[Finite families of aperiodically trapped rays](finite-aperiodic-mirror-traps.md) gives configurations for finitely many chosen directions; the question here quantifies over every direction.
