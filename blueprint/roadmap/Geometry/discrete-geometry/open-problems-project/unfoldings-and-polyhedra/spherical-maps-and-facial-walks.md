# Spherical maps and facial walks

A **spherical map** is a finite connected graph, possibly with loops and parallel edges, with a fixed 2-cell embedding in the sphere: each complementary face is an open disk. The embedding gives a cyclic order of edge ends at each vertex. Regard the two ends of an edge as distinct darts, even when both are at the same vertex. After choosing an orientation of the sphere, write $\rho$ for the permutation that sends each dart to the next dart at its vertex in the induced cyclic order, and $\tau$ for the fixed-point-free involution that exchanges the two darts of each edge.

A **facial walk** follows the sides of the edges around a face. With a consistent choice of side, it is a cycle of the permutation $\rho\tau$: traverse the edge from a dart, reverse the dart at arrival, then take its successor at that vertex. A corner is the corresponding occurrence of a transition from the reversed dart to its successor. The same vertex or edge may occur more than once on a facial walk; the two sides of a bridge belong to the same face. For the map consisting of one isolated vertex, the unique face has an empty boundary walk (no darts or corners).

## The simple-graph model

For the simple-graph model, see [rotation system](../../../../GraphTheory/planar-graphs-and-minors/planar-graphs-of-positive-combinatorial-curvatur/is-rotation-system.md), [face permutation](../../../../GraphTheory/planar-graphs-and-minors/planar-graphs-of-positive-combinatorial-curvatur/face-perm.md), and [embedding in the sphere](../../../../GraphTheory/planar-graphs-and-minors/planar-graphs-of-positive-combinatorial-curvatur/is-spherical.md).

## Depends on

The cyclic order is part of the embedding, not an arbitrary order of the edges of an abstract graph.

## Proof depends on

This is a definition.

## Sources

- Bojan Mohar, [*Bar-Magnet Polyhedra and NS-Orientations of Maps*](https://doi.org/10.1007/s00454-005-1223-x), *Discrete & Computational Geometry* 35 (2006), 481–491, §§1–2: maps are connected and cellular, allow loops and multiple edges, and have facial walks and local rotations. See [the author's copy](https://www.sfu.ca/~mohar/Reprints/2006/BM06_DCG35_Mohar_OrientationofMaps.pdf#page=3).
