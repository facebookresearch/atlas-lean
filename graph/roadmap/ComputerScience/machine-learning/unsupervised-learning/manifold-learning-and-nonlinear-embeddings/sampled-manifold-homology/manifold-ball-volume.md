# Volume inside a ball centred on a manifold

Let $M\subseteq\mathbb R^N$ be a compact smooth $k$-dimensional submanifold without
boundary with finite reach $\tau>0$. For $p\in M$ and $0<r<\tau/2$, one has

$$
\operatorname{vol}_M(M\cap B_r(p))
\ge \cos^k\!\left(\arcsin\frac{r}{2\tau}\right)\,v_k(r).
$$

Here $B_r(p)$ is an open Euclidean ball in the ambient space, $\operatorname{vol}_M$
is the volume for the induced Riemannian metric, and $v_k(r)$ is the Lebesgue
volume of the open radius-$r$ ball in $\mathbb R^k$. In dimension zero the volumes
count points.

## Depends on

- [Manifold of smoothness class n](../../../../../Geometry/differential-geometry/differentiable-manifolds/smooth-structures/smooth-manifold/manifold-of-smoothness-class-n.md)
- [Smooth embeddings](../../../../../Geometry/differential-geometry/differentiable-manifolds/differential-topology/smooth-embeddings/smooth-embedding.md)
- [Compact subset](../../../../../Topology/compactness/compact-subsets/compact-subset.md)
- [Open ball in a pseudometric space](../../../../../Topology/metric-spaces/metric-open-ball.md)
- [Nearest-point fibres in a union of sample balls](nearest-point-fibres.md)
- [Riemannian volume](../../../../../Geometry/differential-geometry/differentiable-manifolds/riemannian-geometry/riemannian-volume/riemannian-volume.md)
- [Normalized Hausdorff Measure euclidean Space](../../../../../Geometry/differential-geometry/differentiable-manifolds/riemannian-geometry/riemannian-volume/normalized-hausdorff-measure-euclidean-s.md) for the volume of a Euclidean ball.
- [Counting measure of a measurable set](../../../../../MeasureTheory/measures/measures-and-countable-additivity/measures/counting-measure.md)

## Proof depends on

- [Tangent space at a point](../../../../../Geometry/differential-geometry/differentiable-manifolds/smooth-structures/smooth-manifold/tangent-space-at-a-point.md)
- [The affine orthogonal projection map](../../../../../Geometry/euclidean-geometry/distances-and-projections/orthogonal-projections-onto-affine-subspaces/the-affine-orthogonal-projection-map.md)
- [The convex projection is $1$-Lipschitz](../../../../../Analysis/hilbert-spaces/hilbert-projection-theorem/lipschitz-with-convex-projection.md) for projection onto the affine tangent space.
- [Inverse function theorem on manifolds](../../../../../Geometry/differential-geometry/differentiable-manifolds/diffeomorphisms-and-local-diffeomorphisms/of-is-invertible-mfderiv.md)
- [Sequences in a compact set have convergent subsequences](../../../../../Topology/topological-spaces/tendsto-subseq.md)
- The tangent projection is nonsingular for $\|q-p\|<\tau/2$; the normal component of a chord of length $r$ is at most $r^2/(2\tau)$ (Niyogi, Smale and Weinberger, Lemmas 5.3 and 5.4; Boissonnat, Lieutier and Wintraecken, Corollaries 2 and 3).
- Orthogonal projection does not increase $k$-volume (Niyogi, Smale and Weinberger, proof of Lemma 5.3).

## Sources

- P. Niyogi, S. Smale and S. Weinberger, [*Finding the Homology of Submanifolds with High Confidence from Random Samples*](https://math.uchicago.edu/~shmuel/NSW1.pdf),
  *Discrete & Computational Geometry*, online edition (2006), §2 (OF3), Proposition 3.2 (OF4: volume convention) and
  §5, Lemmas 5.3 and 5.4 (OF12: volume bound and range of nonsingularity).
- J.-D. Boissonnat, A. Lieutier and M. Wintraecken, [*The reach, metric distortion, geodesic convexity and the variation of tangent spaces*](https://research-explorer.ista.ac.at/download/6671/6741),
  *Journal of Applied and Computational Topology* (2019), §3.1, Corollaries 2 and 3 and the paragraph after the proof of Corollary 3 (tangent balls and local invertibility); §3.3.1, Lemma 10, (9) (chord estimate).
