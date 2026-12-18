# Delgado-Friedrichs-O'Keeffe-Yaghi Classification of Regular Nets

There are exactly five regular three-periodic nets, srs, nbo, dia, pcu and bcu, and exactly one quasiregular net, fcu; these are the default topologies for linking simple building units in reticular chemistry.

A three-periodic net is a connected simple graph $N$ with an embedding in $\mathbb{R}^3$ invariant under a crystallographic group $G\leq\mathrm{Isom}(\mathbb{R}^3)$ whose translations form a lattice of rank 3. For a vertex $v$ of degree $k\geq3$, its vertex figure is the convex hull of the $k$ neighbours of $v$ in the embedding, and its site symmetry is the stabilizer $G_v$. The embedded net is regular if $G$ acts transitively on vertices, the vertex figure is a regular polygon or a regular polyhedron centred at $v$, and $G_v$ restricted to the neighbours of $v$ is the full symmetry group of that figure; it is quasiregular if the same holds with the vertex figure a quasiregular polyhedron (with congruent vertices and two kinds of regular faces alternating around each vertex). A net is regular (quasiregular) if it admits such an embedding.

**Theorem.** Up to isomorphism, the regular three-periodic nets are exactly five: srs (vertex figure equilateral triangle), nbo (square), dia (regular tetrahedron), pcu (regular octahedron) and bcu (cube). The only quasiregular three-periodic net is fcu, with vertex figure a cuboctahedron.

## Context

These nets are the most symmetric ways to connect identical nodes in three dimensions, and the classification underlies the design principle of reticular chemistry that metal-organic and covalent organic frameworks built from highly symmetric building units adopt one of these few topologies.

## Depends on

None.

## Proof depends on

- [Classification of the 32 Crystallographic Point Groups](crystallographic-point-groups-32.md)

## Expansion

The site symmetry $G_v$ is a crystallographic point group containing the full symmetry group of the vertex figure, so by the list of 32 crystallographic point groups the vertex figure must be an equilateral triangle, square, regular hexagon, tetrahedron, octahedron or cube, icosahedral figures and pentagons being excluded by the crystallographic restriction, and the only crystallographic quasiregular polyhedron is the cuboctahedron. For each admissible figure one analyses the possible space groups containing a site of that symmetry and the possible ways adjacent vertex figures can share edges, showing that the net is determined uniquely and that a planar hexagonal figure forces a two-periodic layer rather than a three-periodic net. The resulting nets are identified with srs, nbo, dia, pcu, bcu and fcu by their space groups and coordination sequences. Prerequisites are the crystallographic restriction for site symmetries, a case analysis of edge-sharing compatibility in each admissible space group, and net isomorphism invariants such as coordination sequences.

## Sources

- [O. Delgado Friedrichs, M. O'Keeffe, O. M. Yaghi, Three-periodic nets and tilings: regular and quasiregular nets, Acta Crystallographica A 59 (2003) 22-27](https://doi.org/10.1107/s0108767302018494)
