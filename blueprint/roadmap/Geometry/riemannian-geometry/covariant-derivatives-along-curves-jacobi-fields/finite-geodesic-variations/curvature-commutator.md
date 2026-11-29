# Curvature in a two-parameter family

Let $F:U\to M$ be smooth, with $U$ open in $\mathbb R^2$ and $M$ a smooth finite-dimensional Riemannian manifold without boundary. A smooth field $Z$ along $F$ takes its value at $(s,t)$ in $T_{F(s,t)}M$; it need not be the restriction of a vector field on $M$. Write $D_t,D_s$ for covariant differentiation along the coordinate curves using the Levi-Civita connection. With $T=\partial_tF$, $S=\partial_sF$, one has at every parameter point

$$D_tD_s Z-D_sD_t Z=R(T,S)Z,$$

where $R(X,Y)=[\nabla_X,\nabla_Y]-\nabla_{[X,Y]}$ uses the usual vector-field bracket. The map $F$ need not be an immersion; in particular it is not legitimate to assume $S,T$ are coordinate fields on $M$.

## Proof

Work in a target chart and let $A_i$ be the connection matrix in the $i$-th coordinate direction: $(A_i)^k{}_j=\Gamma^k_{ij}$. If $z$ is the column of components of $Z$, then $D_t z=\partial_t z+\sum_i T^i(A_i\circ F)z$, and likewise for $s$. Expand the commutator. The mixed second derivatives of $z$ cancel, as do the derivatives $\partial_t S^i-\partial_s T^i$ of the coordinate functions of $F$. The four terms containing one derivative of $z$ cancel in pairs. What remains is

$$\sum_{i,j}T^iS^j\bigl(\partial_i A_j-\partial_j A_i+A_iA_j-A_jA_i\bigr)(F)z.$$

The matrix in parentheses is the coordinate curvature in the ordered directions $i,j$. This computes the right side using only $T,S,Z$ at the point. In using symmetry of ordinary mixed partials here or for a variation field, it suffices to work componentwise near the parameter point: take a closed ball around the point inside a larger open ball in the parameter chart. A smooth partition on the closed ball subordinate to the single larger ball gives a cutoff equal to one near the point. Multiply each component by this function and extend by zero to apply mixed-partial symmetry on the whole plane.

## Depends on

- [Covariant derivative along a curve at a time](../has-covariant-deriv-along.md)
- [The Riemann curvature endomorphism](../../curvature-of-riemannian-manifolds/riemann-curvature.md)

## Proof depends on

- [Smooth partitions of unity, applied to one closed parameter ball](../../../differential-topology/partition-of-unity-existence.md)
- [Coordinate curvature of a connection](../../levi-civita-connection/curvature.md)
- [Symmetry of mixed partial derivatives](../../../../Analysis/real-functions/multivariable-calculus/partial-derivatives-and-symmetry-of-mixed-partia/iterated-partial-deriv-commute.md)

## Sources

- J. W. Robbin and D. A. Salamon, [*Introduction to Differential Geometry*, 12 January 2011 manuscript](https://web.archive.org/web/20120526142843id_/http://www.math.ethz.ch:80/~salamon/PREPRINTS/diffgeo.pdf), §4.2.1, Definition 4.11, (4.6)–(4.7), and Theorem 4.12, printed pp. 171–172 (PDF pp. 179–180), for the commutator and its well-definedness in an embedded manifold. The coordinate calculation here uses the intrinsic connection formula of Remark 4.18, (4.15), printed p. 175, rather than the extrinsic proof via the second fundamental form.
- [Tau Ceti Riemannian geometry roadmap, §2.1](https://github.com/TauCetiProject/TauCetiRoadmap/blob/8cc2f79f60ebc394160c214a3d0abd16c3c0aff9/TauCetiRoadmap/RiemannianGeometry/README.md#L1495-L1516), curvature input to the variation calculation.
