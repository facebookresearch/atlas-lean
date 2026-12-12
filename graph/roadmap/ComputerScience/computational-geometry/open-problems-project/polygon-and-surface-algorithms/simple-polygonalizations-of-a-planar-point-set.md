# Simple polygonalizations of a planar point set

Let $P$ be a finite set of $n \ge 3$ points in the plane. A *simple polygonalization* of $P$ is a [simple polygon](../../polygons-and-triangulations/simple-polygons.md) whose vertices are exactly the points of $P$. A simple polygon is given as a cyclic sequence of vertices $v_0, \dots, v_{n-1}$, and a polygonalization is counted as a polygon boundary, not as such a sequence: two cyclic sequences give the same polygonalization when one is obtained from the other by choosing another starting vertex or by traversing it in the opposite direction, that is, when they have the same set of $n$ edges $[v_i, v_{i+1}]$ (indices modulo $n$). Equivalently, by the definition of a simple polygon, a simple polygonalization of $P$ is a [Hamiltonian cycle](../../../../GraphTheory/paths-cycles-connectivity/hamiltonian-cycles/has-hamiltonian-cycle.md) of the complete graph on $P$, as a set of $n$ edges, whose edges drawn as straight segments meet only when consecutive on the cycle, and then only in their shared endpoint. The number of simple polygonalizations of $P$ is written $k(P)$.

## Depends on

- [Simple polygons](../../polygons-and-triangulations/simple-polygons.md)
- [Graph with a Hamiltonian cycle](../../../../GraphTheory/paths-cycles-connectivity/hamiltonian-cycles/has-hamiltonian-cycle.md)

## Sources

- [The Open Problems Project, problem 16](https://topp.openproblem.net/p16), source file `Problems/P.000016` at revision [e82a6ed](https://github.com/edemaine/topp/tree/e82a6ed90c6e5ee6f6b8b3ad16b356f570864d4d/Problems): Statement (a simple polygonalization as a simple polygon on the given points) and Partial and Related Results (the edge-set convention: simple polygonalizations as noncrossing Hamiltonian cycles).
