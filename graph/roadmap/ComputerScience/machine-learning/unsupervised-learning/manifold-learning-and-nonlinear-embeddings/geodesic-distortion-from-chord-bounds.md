# Geodesic distortion from chord bounds

Let $\mathcal M\subset\mathbb R^N$ be a compact smooth submanifold with the
induced Riemannian metric. Fix integers $1\le M\le N$, an $M\times N$ real
matrix $\Phi$ with orthonormal rows and $0<\varepsilon<1$. Put
$c_\pm=(1\pm\varepsilon)\sqrt{M/N}$.

Suppose every pair $x,y\in\mathcal M$ satisfies the chord bounds

$$
c_-\|x-y\|_2\le \|\Phi x-\Phi y\|_2\le c_+\|x-y\|_2.
$$

Then for any two distinct points $x,y$ in the same component of $\mathcal M$,

$$
c_-d_{\mathcal M}(x,y)\le d_{\Phi\mathcal M}(\Phi x,\Phi y)
\le c_+d_{\mathcal M}(x,y).
$$

Each distance is intrinsic: it is the infimum of path lengths measured in
its own ambient Euclidean space, with paths confined to the indicated
manifold. In particular the middle term uses paths on the image, not chords
in $\mathbb R^M$.

## Expansion

The statement follows Corollary 3.1 and its proof in §3.3. The proof needs both directions of the path-length comparison, and the graph states neither in the form required.

- Upper bound: for a path $\gamma$ on $\mathcal M$ from $x$ to $y$, the length of $\Phi\circ\gamma$, a supremum over partitions of sums of chords, is at most $c_+$ times the length of $\gamma$ by the upper chord bound on each partition. Then $d_{\Phi\mathcal M}(\Phi x,\Phi y)$ is at most the length of $\Phi\circ\gamma$; take the infimum over $\gamma$.
- Lower bound: the lower chord bound makes $\Phi$ injective on $\mathcal M$, with inverse $c_-^{-1}$-Lipschitz on $\Phi\mathcal M$. So every path on $\Phi\mathcal M$ from $\Phi x$ to $\Phi y$ is $\Phi\circ\gamma$ for a path $\gamma$ on $\mathcal M$ from $x$ to $y$ whose length is at most $c_-^{-1}$ times that of $\Phi\circ\gamma$; take the infimum over paths on the image.
- A good expansion adds the comparison of path lengths under a map with a chord bound, the lifting of paths through the inverse on the image, and the identification of the Riemannian distance with the induced length distance used on each side.

## Depends on

- [Manifold of smoothness class n](../../../../Geometry/differential-geometry/differentiable-manifolds/smooth-structures/smooth-manifold/manifold-of-smoothness-class-n.md)
- [Smooth embeddings](../../../../Geometry/differential-geometry/differentiable-manifolds/differential-topology/smooth-embeddings/smooth-embedding.md)
- [Riemannian manifold (distance equal to path length)](../../../../Geometry/differential-geometry/differentiable-manifolds/riemannian-geometry/riemannian-distance-and-lengths-of-curves/riemannian-manifold.md)
- [Length of a path in a manifold](../../../../Geometry/differential-geometry/differentiable-manifolds/riemannian-geometry/riemannian-distance-and-lengths-of-curves/length-of-a-path-in-a-manifold.md)
- [Riemannian extended distance](../../../../Geometry/differential-geometry/differentiable-manifolds/riemannian-geometry/riemannian-distance-and-lengths-of-curves/riemannian-extended-distance.md)
- [Induced length distance](../../../../Geometry/metric-geometry/geodesics-in-metric-spaces/induced-length-metric-and-length-spaces/induced-length-edist.md)

## Proof depends on

- [Length of a $C^1$ curve](../../../../Analysis/real-functions/multivariable-calculus/integration-in-several-variables/length-of-a-curve/curve-length-eq-integral-norm-deriv.md)
- [The length distance is at most the length of any path](../../../../Geometry/metric-geometry/geodesics-in-metric-spaces/induced-length-metric-and-length-spaces/induced-length-edist-le-e-variation-on.md)

## Sources

- R. G. Baraniuk and M. B. Wakin, [*Random Projections of Smooth Manifolds*](https://people.mines.edu/mwakin/wp-content/uploads/sites/262/2024/06/randProjManifolds-19sept2007.pdf),
  authors' manuscript of October 2006, revised September 2007, with its own
  page numbers, p. 4, footnote 2 (orthoprojector); §3.1,
  Corollary 3.1, (4) and (5), p. 8, and the deterministic implication in
  §3.3, p. 13 (geodesic distances for a projection satisfying (4)).
  Journal version: [*Foundations of Computational Mathematics*](https://doi.org/10.1007/s10208-007-9011-z)
  9(1) (2009), pp. 51 to 77 (not read; unverified).
- Acceptance of the version read: the publisher's [article page](https://doi.org/10.1007/s10208-007-9011-z) lists the paper as received on 2 October 2006, revised on 18 September 2007 and accepted on 21 September 2007 (page read 19 December 2026). The manuscript read is dated October 2006, revised September 2007, and its PDF file records its creation on 18 September 2007.
