# Polycube unfolding on the original grid

**Question (TOPP 64).** Is there a genus-zero orthogonal polyhedron built by joining cubes face to face whose surface cannot be unfolded into a single nonoverlapping planar net by cutting only along edges of its original boundary cube cells? All such edges are available for cutting, including the seam between two coplanar boundary squares. Cuts through the interiors of the original squares are not allowed.

## Cutting models and a related result

- **Maximal-facet edges only.** Cuts follow edges of the polyhedron, not seams inside a planar facet.
- **Original cube grid.** The individual boundary squares determine the cut lines, including the coplanar seams. This is the grid in the question.
- **Grid refinement.** For a general orthogonal polyhedron, the vertex-plane grid comes from slicing with coordinate-parallel planes through the vertices. A grid refinement further subdivides the resulting rectangles, allowing cuts along the new lines as well. The vertex-plane grid is defined from the polyhedron's vertices, not from an assembly of cubes.

Damian, Demaine, Flatland, and O'Rourke (2017, §3.3, Theorem 2) show that an orthogonal polyhedron of genus at most two can be unfolded to a simple planar orthogonal polygon using linear grid refinement. Section 3.3 credits Chang and Yen (2015) for the genus-zero case. The theorem allows the additional cut lines of the refined grid; it does not require the cuts to stay on the original cube-cell edges.

## Depends on

- [Fixed polycubes](../../../../Combinatorics/tilings-board-placements/fixed-polycubes/fixed-polycube.md)

## Proof depends on

The question does not assume an answer. The refined result is context, not a proof prerequisite.

## Sources

- [The Open Problems Project, problem 64: Edge-Unfolding Polycubes](https://topp.openproblem.net/p64), Statement and Partial and Related Results.
- Mirela Damian, Erik D. Demaine, Robin Flatland, and Joseph O'Rourke, *Unfolding Genus-2 Orthogonal Polyhedra with Linear Refinement*, **Graphs and Combinatorics** 33(5), 1357–1379 (2017), §1 and §3.3, Theorem 2. [DOI](https://doi.org/10.1007/s00373-017-1849-5); [author-posted copy](https://erikdemaine.org/papers/Genus2Unfolding_GC/paper.pdf).
