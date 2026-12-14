# Shortest tours of solid grid graphs

**Question as posed (TOPP 54).** In a solid grid graph, the vertices are a finite set of square-lattice points joined at unit distance and their lattice complement is connected. What is the complexity of a shortest closed tour visiting every vertex, when travel distances are shortest-path distances in the graph?

Related Atlas material: [Graph with a Hamiltonian cycle](../../../../../GraphTheory/paths-cycles-connectivity/hamiltonian-cycles/has-hamiltonian-cycle.md).

## Depends on

The induced square-lattice graph, its lattice complement and its shortest-path metric.
Revisiting a grid vertex along a shortest path is allowed; the question asks for a tour in the shortest-path metric, not necessarily a Hamiltonian cycle of grid edges.

## Proof depends on

The question does not assume an answer.

## Expansion

Measure distance along edges of the graph, not ambient distance. Use connectivity of the lattice complement to express the no-holes condition.

## Sources

- [The Open Problems Project, problem 54](https://topp.openproblem.net/p54).
