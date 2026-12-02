# Alternating edge orientations on polyhedral maps

**Question as posed (TOPP 32).** Which 3-connected planar graphs can have their edges oriented so that, around every vertex in the embedding's cyclic order, incoming and outgoing edges alternate? At an even-degree vertex they alternate strictly; at an odd-degree vertex exactly one cyclically consecutive pair has the same direction.

**Published result.** For a graph embedded on the sphere, form an auxiliary graph on its odd-degree vertices, joining two distinct vertices when they lie on the same facial walk. Mohar proves that an alternating orientation exists if and only if the auxiliary graph has a perfect matching.

## Depends on

The spherical embedding supplies the cyclic order of edge ends at each vertex.

- [Straight-line planar graph](../../../../GraphTheory/planar-graphs-and-minors/straight-line-planar-drawings/is-planar.md): planarity of the input graph.
- [Rotation system](../../../../GraphTheory/planar-graphs-and-minors/planar-graphs-of-positive-combinatorial-curvatur/is-rotation-system.md): the cyclic order of darts at each vertex.
- [Embedding in the sphere](../../../../GraphTheory/planar-graphs-and-minors/planar-graphs-of-positive-combinatorial-curvatur/is-spherical.md): the spherical embedding for that rotation system.

## Proof depends on

The question does not assume an answer.

## Expansion

Keep the cyclic order from the spherical embedding. At odd degree one like pair is allowed across the entire cycle, including its last-to-first transition.

## Sources

- [The Open Problems Project, problem 32](https://topp.openproblem.net/p32).
- [Bar-Magnet Polyhedra and NS-Orientations of Maps](https://doi.org/10.1007/s00454-005-1223-x).
