# Cells, edges and vertices of a planar Voronoi diagram, as a statement

For `n ≥ 2` distinct sites, the closed cells
are the finite intersections of the other sites' closed bisector half-planes, giving convex
polygonal regions that may be unbounded. There are `n` distinct cells and they cover the plane;
all distance minimizers are retained at ties. Vertices have at least three nearest sites.
The nonempty pair-edges are exactly the connected components of the two-nearest-site locus,
open relative to their perpendicular bisectors. Each is a nondegenerate open segment, an open
ray, or a line; its closure adds precisely its finite endpoints, all of which are vertices.
The embedding expresses distinctness, and no general position assumption is imposed.

## Sources

- D. M. Mount, *CMSC 754: Computational Geometry*, University of Maryland, Spring 2020, Lecture 11, pp. 67–69, https://www.cs.umd.edu/class/spring2020/cmsc754/Lects/cmsc754-spring2020-lects.pdf; F. Aurenhammer, "Voronoi diagrams — a survey of a fundamental geometric data structure", *ACM Computing Surveys* 23(3), 1991, p. 347. The cells here are closed; Mount starts with strict cells and takes closures for the diagram. Polygonality is expressed by the finite half-plane intersection, without a boundedness requirement.
