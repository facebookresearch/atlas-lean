# Steiner triangulation of a planar point set

Let $S$ be a finite, noncollinear set of points in the Euclidean plane. A **Steiner triangulation** of $S$ triangulates the convex hull of $S$ with a finite vertex set $V$ satisfying

$$
S\subseteq V\subseteq \operatorname{conv}(S).
$$

Every input point is a vertex. The vertices in $V\setminus S$ are the **Steiner points**; they can lie in the interior or on the boundary of the hull. The weight is the total Euclidean length of the edges of the triangulation on $V$, counting each edge once.

## Depends on

- [Convex hull of a finite planar point set](../../convex-hull-algorithms/convex-hull-of-a-finite-planar-point-set.md)
- [Triangulation and edge weight for a prescribed vertex set](minimum-weight-triangulation-on-the-given-vertices.md)

## Proof depends on

None.

## Sources

- D. Eppstein, [“Approximating the minimum weight Steiner triangulation”](https://doi.org/10.1007/BF02574002), *Discrete & Computational Geometry* 11 (1994), 163–191: [author version](https://ics.uci.edu/~eppstein/pubs/Epp-DCG-94.pdf), §1 (additional vertices and total edge length) and §2.1 (clipping at the original convex hull, including boundary Steiner vertices).
