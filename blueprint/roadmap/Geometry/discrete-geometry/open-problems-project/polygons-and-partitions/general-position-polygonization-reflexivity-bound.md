# A general-position upper bound for polygonization reflexivity

Let $S$ be a set of $n \ge 3$ points in the plane in general position, meaning that no three points of $S$ are collinear. There is a simple polygon whose vertex set is exactly $S$ and in which at most $5\lfloor (n-2)/12 \rfloor + 4$ vertices have interior angle strictly greater than $\pi$.

## Depends on

- [Simple polygons](../../../../ComputerScience/computational-geometry/polygons-and-triangulations/simple-polygons.md)

## Proof depends on

The published proof keeps a prescribed convex-hull edge $pq$ (the stronger bound in Corollary 8). Lemma 3 splits the point set into two subsets with a single common point $t$. Their convex hulls meet only at $t$, and the joining triangle $pqt$ contains no other input point. The edges $pt$ and $tq$ lie on the hulls of the respective subsets. Removing these edges from the two polygonizations and closing the joined chains with $pq$ produces a polygonization; the common vertex $t$ can contribute at most one additional reflex angle.

Section 4 reports a computer-aided order-type check giving at most four reflex vertices for every hull-edge-constrained 13-point instance. The paper's check is not independently reproduced here. In the induction used for Corollaries 7–8, each split off of a 13-point subset reduces the remaining size by 12 and costs at most five reflex vertices, including the join. The small residual cases contribute at most four.

## Expansion

The convex-hull subdivision and gluing argument and the finite order-type bound are proof prerequisites; none is a hypothesis of the statement.

## Sources

- E. Ackerman, O. Aichholzer and B. Keszegh, [Improved Upper Bounds on the Reflexivity of Point Sets](https://cccg.ca/proceedings/2007/01b1full.pdf), *Proceedings of the 19th Canadian Conference on Computational Geometry* (2007), Theorem 2, Lemma 3, Corollaries 7–8, and §6.
