# Size of the anchor and tangent sample

Let $\mathcal M\subset\mathbb R^N$ be a nonempty compact smooth submanifold of
positive dimension $K$ with the induced Riemannian metric, volume $V$,
condition number $1/\tau$ with $0<\tau<\infty$, and geodesic covering
regularity $R$ up to scale $T_0>0$. For $0<\varepsilon<1$, put

$$
T=\frac{\varepsilon^2\tau}{3100N},\qquad
\delta=\frac{\varepsilon}{1033\sqrt N}.
$$

Suppose $T\le T_0$. Let $A\subseteq\mathcal M$ attain the geodesic covering
number $G(T)$. At each anchor $a\in A$ one can choose a finite subset $Q_a$
of the closed unit ball in the tangent space $T_a\mathcal M$, based at the
origin, with $|Q_a|\le (3/\delta)^K$ such that every vector in that ball is
at Euclidean distance at most $\delta$ from some $q\in Q_a$.

For any such choices the sample

$$
B=\bigcup_{a\in A}\bigl(\{a\}\cup\{a+Tq:q\in Q_a\}\bigr)
$$

satisfies

$$
|B|\le \frac{R^K V K^{K/2}}{T^K}\bigl(1+(3/\delta)^K\bigr)
\le \frac{3100^{2K}K^{K/2}N^{3K/2}R^K V}{\varepsilon^{3K}\tau^K}.
$$

## Depends on

- [Manifold of smoothness class n](../../../../Geometry/differential-geometry/differentiable-manifolds/smooth-structures/smooth-manifold/manifold-of-smoothness-class-n.md)
- [Smooth embeddings](../../../../Geometry/differential-geometry/differentiable-manifolds/differential-topology/smooth-embeddings/smooth-embedding.md)
- [Riemannian manifold (distance equal to path length)](../../../../Geometry/differential-geometry/differentiable-manifolds/riemannian-geometry/riemannian-distance-and-lengths-of-curves/riemannian-manifold.md)
- [Tangent space at a point](../../../../Geometry/differential-geometry/differentiable-manifolds/smooth-structures/smooth-manifold/tangent-space-at-a-point.md)
- [Riemannian volume](../../../../Geometry/differential-geometry/differentiable-manifolds/riemannian-geometry/riemannian-volume/riemannian-volume.md)
- [Condition number from the normal bundle](normal-bundle-condition-number.md)
- [Geodesic covering number](geodesic-covering-number.md)
- [Geodesic covering regularity](geodesic-covering-regularity.md)

## Proof depends on

- [Volumetric covering bound for Euclidean balls](../../../../Analysis/banach-spaces/geometry-of-banach-spaces/metric-and-nonlinear-geometry/euclidean-ball-net.md)

## Sources

- R. G. Baraniuk and M. B. Wakin, [*Random Projections of Smooth Manifolds*](https://people.mines.edu/mwakin/wp-content/uploads/sites/262/2024/06/randProjManifolds-19sept2007.pdf),
  authors' manuscript of October 2006, revised September 2007, with its own
  page numbers, §§2.1 to 2.3, pp. 6 to 8 (geometric data);
  §3.2.2, (8) and (9), pp. 9 and 10 (anchors, nets and sample); §3.2.5,
  pp. 12 and 13 (scales and the count immediately before (11)).
  Journal version: [*Foundations of Computational Mathematics*](https://doi.org/10.1007/s10208-007-9011-z)
  9(1) (2009), pp. 51 to 77 (not read; unverified).
- Acceptance of the version read: the publisher's [article page](https://doi.org/10.1007/s10208-007-9011-z) lists the paper as received on 2 October 2006, revised on 18 September 2007 and accepted on 21 September 2007 (page read 19 December 2026). The manuscript read is dated October 2006, revised September 2007, and its PDF file records its creation on 18 September 2007.
