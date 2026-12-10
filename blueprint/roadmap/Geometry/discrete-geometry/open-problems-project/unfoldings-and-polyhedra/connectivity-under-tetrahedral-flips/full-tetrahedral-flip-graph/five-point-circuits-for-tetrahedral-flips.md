# Five-point circuits and fixed-vertex tetrahedral flips

Let $A\subset\mathbb R^3$ be a finite point set with three-dimensional convex hull and no four points coplanar. Let $T$ be a geometric tetrahedralization of $\operatorname{conv}(A)$ with vertex set exactly $A$. For a five-point set $C\subseteq A$, take its Radon partition $C=C_+\sqcup C_-$. The two local triangulations have maximal tetrahedra

$$
\mathcal T_\pm(C)=\{\operatorname{conv}(C\setminus\{p\}):p\in C_\pm\}.
$$

When the sides of the partition have sizes $2$ and $3$, either complete family contained in $T$ can be replaced by the other. This is a geometric 2-to-3 or 3-to-2 flip that retains every site of $A$. A partition of sizes $1$ and $4$ instead gives a vertex insertion or deletion and does not give a fixed-vertex move. Under the no-four-coplanar hypothesis, there are no other circuit sizes or types of fixed-vertex geometric bistellar flip.

## Depends on

- [General position of affine points](../../../../part-01/convex-and-general-position-of-point-sets/is-general-position.md). Since every set of four sites is affinely independent, a minimal affine dependence uses exactly five sites.
- A geometric tetrahedralization is a simplicial subdivision of the convex hull; the maximal simplices are nondegenerate tetrahedra, and simplices meet only in common faces.

## Proof depends on

- The signed affine dependence of a circuit is unique up to a nonzero scale and has no zero coefficient. Its positive and negative supports give the Radon partition, unordered if the sign is not fixed. The convex hulls of the two supports intersect in their relative interiors.
- The two circuit triangulations and the common-link rule for a geometric bistellar flip: Pournin and Liebling, §2, Theorem 3 and Definition 4; Santos, §1.2, Lemma 1.13 and Definition 1.14.

Each maximal simplex in a triangulation of $C$ omits one vertex. The circuit theorem groups the simplices according to the side from which the omitted vertex comes. For a $2\mid3$ partition, the two tetrahedra on one side share the triangle on the three-point support, and the three on the other share the edge on the two-point support. Both triangulations cover the same convex hull and use all five vertices. To apply the common-link rule, require the **whole** departing family to occur in $T$. Its tetrahedra are maximal, so each link consists of only the empty face. The rule replaces exactly those tetrahedra, with no change outside their support.

For a $1\mid4$ partition, the singleton lies strictly inside the convex hull of the other four sites. The one-tetrahedron triangulation omits the singleton, whereas the four-tetrahedron triangulation uses it. This changes the vertex set even though the convex hull of the local region stays fixed.

## Sources

- L. Pournin and T. M. Liebling, [*Constrained paths in the flip-graph of regular triangulations*](https://doi.org/10.1016/j.comgeo.2006.07.001), *Computational Geometry* 37(2) (2007), 134–140, §2, Figure 1(d), Theorem 3 and Definition 4.
- F. Santos, *Geometric bistellar flips: the setting, the context and a construction*, Proceedings of the International Congress of Mathematicians, Madrid (2006); [author version](https://arxiv.org/abs/math/0601746v1), §1.2, signed circuits and the local replacement rule.
