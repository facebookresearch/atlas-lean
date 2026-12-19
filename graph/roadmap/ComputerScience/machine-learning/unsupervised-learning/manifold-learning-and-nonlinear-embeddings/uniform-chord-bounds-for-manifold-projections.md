# Uniform chord bounds for random projections of manifolds

Let $\mathcal M\subset\mathbb R^N$ be a nonempty compact smooth submanifold of
positive dimension $K$ with the induced Riemannian metric, volume $V$ and
condition number $1/\tau$ with $0<\tau<\infty$. Fix $0<\varepsilon<1$ and
$0<\rho<1$. Assume geodesic covering regularity $R$ up to scale $T_0$, where
$T_0\ge T=\varepsilon^2\tau/(3100N)$.

For integers $1\le M\le N$, take $M$ vectors in $\mathbb R^N$ whose $MN$
coordinates are independent standard normal random variables. Apply
Gram–Schmidt to obtain the orthonormal rows of the random orthoprojector
$\Phi$ on the event of linear independence. The target is the following
sufficient dimension bound: if

$$
M\ge\frac{4-2\ln\rho}{\varepsilon^2/338-\varepsilon^3/6591}
\ln\!\left(\frac{3100^{2K}K^{K/2}N^{3K/2}R^K V}{\varepsilon^{3K}\tau^K}\right),
$$

then with probability at least $1-\rho$ the following inequalities hold
simultaneously for all distinct $x,y\in\mathcal M$:

$$
(1-\varepsilon)\sqrt{M/N}\le
\frac{\|\Phi x-\Phi y\|_2}{\|x-y\|_2}\le (1+\varepsilon)\sqrt{M/N}.
$$

## Expansion

1. Apply the random orthoprojector form of Johnson–Lindenstrauss to the anchor and tangent sample with distortion $\varepsilon/13$, checking the dimension and failure probability in (10) against the sample size.
2. Extend the bounds from each tangent net to the whole tangent space at its anchor, with isometry constant $2\varepsilon/13$ (this uses $\delta\le\varepsilon/26$), and then to the tangent space at every point of $\mathcal M$ by controlling how far tangent spaces turn between nearby points (Lemma 2.2), as in Lemma 3.1, which needs $T/\tau<1/4$.
3. For pairs at geodesic distance at most $10T$, combine the curvature bound for geodesics (Lemma 2.1) with the tangent-space bounds, as in Lemma 3.2.
4. For pairs at geodesic distance more than $10T$, use their separation in ambient distance (Lemma 2.3) and the bounds on differences of sample points, as in Lemma 3.3. Then check that both resulting constants are at most $\varepsilon$ at the scales of §3.2.5.
5. The graph has no pages for the geometric inputs of these steps (Lemmas 2.1 to 2.3, the extension from a net to a tangent space, and Lemmas 3.1 to 3.3). A good expansion adds them from a settled source before this statement is given proof prerequisites.

## Depends on

- [Manifold of smoothness class n](../../../../Geometry/differential-geometry/differentiable-manifolds/smooth-structures/smooth-manifold/manifold-of-smoothness-class-n.md)
- [Smooth embeddings](../../../../Geometry/differential-geometry/differentiable-manifolds/differential-topology/smooth-embeddings/smooth-embedding.md)
- [Riemannian manifold (distance equal to path length)](../../../../Geometry/differential-geometry/differentiable-manifolds/riemannian-geometry/riemannian-distance-and-lengths-of-curves/riemannian-manifold.md)
- [Riemannian volume](../../../../Geometry/differential-geometry/differentiable-manifolds/riemannian-geometry/riemannian-volume/riemannian-volume.md)
- [Condition number from the normal bundle](normal-bundle-condition-number.md)
- [Geodesic covering regularity](geodesic-covering-regularity.md)
- [Gaussian (normal) distribution on the real line](../../../../Probability/distributions/continuous/gaussian-and-log-normal-laws/normal-distribution-on-the-real-line/gaussian-distribution-on-the-real-line.md)
- [Independent random variables](../../../../Probability/foundations/independence-and-zero-one-laws/independent-events-and-random-variables/independence/i-indep-fun.md)

## Proof depends on

- [Size of the anchor and tangent sample](size-of-the-anchor-and-tangent-sample.md)
- [Distributional Johnson–Lindenstrauss lemma](../../../randomized-algorithms/probabilistic-analysis-tools/distributional-johnsonlindenstrauss-lemma.md)

## Background

- [Johnson–Lindenstrauss lemma](../../../../Geometry/metric-geometry/metric-embeddings/johnson-lindenstrauss.md)
- [Geodesic distortion from chord bounds](geodesic-distortion-from-chord-bounds.md)

## Sources

- R. G. Baraniuk and M. B. Wakin, [*Random Projections of Smooth Manifolds*](https://people.mines.edu/mwakin/wp-content/uploads/sites/262/2024/06/randProjManifolds-19sept2007.pdf),
  authors' manuscript of October 2006, revised September 2007, with its own
  page numbers, p. 4, footnote 2 and Lemma 1.1 (random projection);
  §§2.1 to 2.3, pp. 6 to 8 (geometry); Theorem 3.1, (4), p. 8 (target);
  §§3.2.2 to 3.2.5, pp. 9 to 13, especially (10), Lemmas 3.1 to 3.3 and
  the explicit dimension in (11) (steps and parameters).
- R. G. Baraniuk and M. B. Wakin, [*Random Projections of Smooth Manifolds*](https://doi.org/10.1007/s10208-007-9011-z),
  *Foundations of Computational Mathematics* 9(1) (2009), pp. 51 to 77, journal
  version, Theorem 3.1 (not read; unverified).
- Acceptance of the version read: the publisher's [article page](https://doi.org/10.1007/s10208-007-9011-z) lists the paper as received on 2 October 2006, revised on 18 September 2007 and accepted on 21 September 2007 (page read 19 December 2026). The manuscript read is dated October 2006, revised September 2007, and its PDF file records its creation on 18 September 2007.
- For comparison only: K. L. Clarkson, [*Tighter Bounds for Random Projections of Manifolds*](https://www.kenclarkson.org/jl_manifold/p.pdf),
  author's version dated 22 July 2008, Theorems 1.5 and 1.6, pp. 6 and 7
  (bounds using other geometric parameters); [proceedings version](https://doi.org/10.1145/1377676.1377685),
  24th Annual Symposium on Computational Geometry (2008), pp. 39 to 48 (not read; unverified).
