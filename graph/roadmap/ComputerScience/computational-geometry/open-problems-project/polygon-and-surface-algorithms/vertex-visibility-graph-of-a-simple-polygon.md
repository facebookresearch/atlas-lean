# Vertex visibility graph of a simple polygon

Let $P$ be a [simple polygon](../../polygons-and-triangulations/simple-polygons.md) with vertices $v_0, \dots, v_{n-1}$ in boundary order, regarded as the closed region formed by its boundary and its interior. Two distinct vertices $v_i$ and $v_j$ *see* each other when the closed segment $[v_i, v_j]$ is contained in $P$, that is, no point of the segment is exterior to $P$; the segment may touch the boundary of $P$. The *vertex visibility graph* of $P$ is the simple graph on $\{0, \dots, n-1\}$ in which $i$ and $j$ are adjacent exactly when $v_i$ and $v_j$ see each other.

Each boundary edge $[v_i, v_{i+1}]$ (indices modulo $n$) lies in $P$, so the vertex visibility graph contains the [Hamiltonian cycle](../../../../GraphTheory/paths-cycles-connectivity/hamiltonian-cycles/has-hamiltonian-cycle.md) $0, 1, \dots, n-1$, the *boundary cycle* of $P$.

## Depends on

- [Simple polygons](../../polygons-and-triangulations/simple-polygons.md)
- [Graph with a Hamiltonian cycle](../../../../GraphTheory/paths-cycles-connectivity/hamiltonian-cycles/has-hamiltonian-cycle.md)

## Sources

- J. O'Rourke, *Art Gallery Theorems and Algorithms*, Oxford University Press, 1987, <https://www.science.smith.edu/~jorourke/books/ArtGalleryTheorems/>: §1.1 (a point $x$ of a polygon $P$ sees a point $y$ of $P$ "if the line segment $xy$ is a subset of $P$", where "$xy$ may touch $\partial P$ at one or more points"), §7.2 (two vertices are adjacent in the vertex visibility graph "if and only if the line segment determined by the associated vertices is at no point exterior to the polygon"; "a visibility graph must contain at least one Hamiltonian cycle, corresponding to the boundary").
