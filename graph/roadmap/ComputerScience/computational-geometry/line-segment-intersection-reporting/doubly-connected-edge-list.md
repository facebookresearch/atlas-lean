# Doubly-connected edge list

A *doubly-connected edge list* with $n_V$ vertices, $n_H$ half-edges and $n_F$ faces consists of three finite tables of records, indexed by $\{0, \dots, n_V - 1\}$, $\{0, \dots, n_H - 1\}$ and $\{0, \dots, n_F - 1\}$:

- each *vertex* record stores its coordinates, a point of $\mathbb{R}^2$, and the index of an outgoing half-edge;
- each *half-edge* record $e$ stores the indices of its origin vertex $e.\mathrm{org}$, of its *twin* $e.\mathrm{twin}$, of the face $e.\mathrm{left}$ to its left, and of the next and previous half-edges $e.\mathrm{next}$ and $e.\mathrm{prev}$ along a boundary walk of that face; its destination is $e.\mathrm{twin}.\mathrm{org}$, and its segment is the closed segment from the coordinates of its origin to those of its destination;
- each *face* record stores an optional half-edge of its outer boundary and a list with one half-edge of each inner boundary; these are the face's *representatives*.

The list is *valid*, that is, it represents the subdivision of the plane induced by a planar straight-line graph, which need not be connected, when the following four conditions hold.

1. *Pointer invariants.* The twin map is an involution without fixed points; next and previous are mutually inverse; the origin of $e.\mathrm{next}$ is the destination of $e$, and $e.\mathrm{next}$ has the same left face as $e$; the outgoing half-edge stored at each vertex has its origin there; every representative of a face has that face on its left; and every half-edge $e$ is reached by iterating next from exactly one of the representatives of its left face (counted by position in the face record).
2. *Straight-line drawing.* Distinct vertices have distinct coordinates, the origin and destination of every half-edge are distinct, and for distinct half-edges $e, f$ that are not twins, every common point of their segments is an endpoint of both.
3. *Rotation.* For every half-edge $e$ and every half-edge $f \ne e.\mathrm{next}$ with origin the destination of $e$, the direction of $e.\mathrm{next}$ comes strictly before the direction of $f$ in the clockwise order of directions that starts just after the direction of $e.\mathrm{twin}$.
4. *Faces.* Let the drawing be the union of the segments. There is an injective assignment of a region to every face whose regions are exactly the connected components of the complement of the drawing, such that for every half-edge $e$, the points at a small enough positive distance to the left of the midpoint of $e$, along its left normal, lie in the region of $e.\mathrm{left}$; exactly one region is unbounded; a face has an outer representative exactly when its region is bounded; and the boundary walk that follows next from a representative returns to it within $n_H$ steps, with $\sum_e (x_{\mathrm{org}(e)} y_{\mathrm{dest}(e)} - x_{\mathrm{dest}(e)} y_{\mathrm{org}(e)})$ over its half-edges positive for the outer representative and nonpositive for every inner one.

## Sources

- D. M. Mount, *CMSC 754: Computational Geometry*, lecture notes, University of Maryland, Spring 2020, <https://www.cs.umd.edu/class/spring2020/cmsc754/Lects/cmsc754-spring2020-lects.pdf>: Lecture 10, "Doubly-connected Edge List": vertex, half-edge and face records, under the assumption that faces have no holes
- *Geometric Algorithms*, course slides, Utrecht University, 2023, "Subdivision representation and map overlay", <https://ics-websites.science.uu.nl/docs/vakken/ga/2023/slides/slides2b.pdf>: slides 11 and 24, faces with one outer boundary (none for the unbounded face) and zero or more inner boundaries, stored as OuterComponent and InnerComponents
