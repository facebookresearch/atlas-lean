# Counting angles smaller than π in a pseudotriangulation

Let a pseudotriangulation of $n\ge 3$ planar points, no three collinear, have $e$ distinct edges and $p$ pseudotriangles. Let $q$ be the number of points at which it is not pointed.

At each vertex $v$, count the sectors between consecutive incident edges in circular order, including the exterior sector at a hull vertex. If $d(v)$ edges meet at $v$, the number of sectors of angle smaller than $\pi$ is $d(v)-1$ at a pointed vertex and $d(v)$ otherwise.

These smaller sectors correspond bijectively to incidences of a pseudotriangle with one of its three corners. Thus

$$
3p=2e-(n-q).
$$

## Depends on

- [Pseudotriangulations of a planar point set](pseudotriangulations-of-a-planar-point-set.md)
- [Plane graph of a pseudotriangulation](plane-graph-of-a-pseudotriangulation.md)

## Proof depends on

- [Twice the number of edges](../../../GraphTheory/graphs-subgraphs-homomorphisms/the-degree-sum-formula/twice-the-number-of-edges.md)

## Expansion

Identify the sectors on a sufficiently small circle about each vertex. Distinguish the exterior sector from the angles of the bounded faces, including at a vertex of degree two. Count the smaller sectors by vertex and by face.

## Sources

Derived here by counting the corners of the pseudotriangles.
