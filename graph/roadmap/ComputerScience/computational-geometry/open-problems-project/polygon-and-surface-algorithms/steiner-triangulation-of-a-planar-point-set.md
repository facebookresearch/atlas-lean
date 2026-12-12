# Steiner triangulation of a planar point set

Let $S$ be a finite, noncollinear set of points in the Euclidean plane. A **Steiner triangulation** of $S$ is a straight-line triangulation with vertex set $V$, where $V$ is any finite subset of the plane containing $S$. The triangles partition $\operatorname{conv}(V)$, the convex hull of the full vertex set.

The vertices in $V\setminus S$ are the **Steiner points**. They need not lie in $\operatorname{conv}(S)$. The weight is the total Euclidean length of all edges of the triangulation on $V$, counting each edge once.

## Depends on

- [Convex hull of a finite planar point set](../../convex-hull-algorithms/convex-hull-of-a-finite-planar-point-set.md)
- [Triangulation and edge weight for a prescribed vertex set](minimum-weight-triangulation-on-the-given-vertices.md)

## Proof depends on

None.

## Sources

- D. Eppstein, [“Approximating the minimum weight Steiner triangulation”](https://doi.org/10.1007/BF02574002), *Discrete & Computational Geometry* 11 (1994), 163–191: [author version](https://ics.uci.edu/~eppstein/pubs/Epp-DCG-94.pdf), §1, which allows a superset of the input vertices and uses total edge length.
- C. J. Bishop, [“Minimal weight Steiner triangulations need not exist”](https://math.stonybrook.edu/~bishop/papers/mwst_v2.pdf), §1, p. 1: definitions of a triangulation of a finite point set and a Steiner triangulation on a finite containing set.
