# Rational approximation with poles in the given neighborhood

Let $U\subseteq\mathbb C$ be open, let $K\subseteq U$ be compact, and let $f:U\to\mathbb C$ be complex differentiable at every point of $U$. There is a sequence of rational functions converging uniformly to $f$ on $K$ such that every pole of each approximant, counted as a point of the Riemann sphere, lies in $U\setminus K$. In particular, infinity is not an allowed pole.

## Depends on

- [Topological space](../../../../../Topology/topological-spaces/topological-space.md)
- [Compact subset](../../../../../Topology/compactness/compact-subsets/compact-subset.md)
- [Fréchet derivative at a point](../../../../calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md): complex differentiability at every point of the open neighborhood.
- [Chordal distance on the Riemann sphere](../../../../../Dynamics/complex-dynamics/fatou-components-of-rational-maps/chordal-dist.md): the spherical topology on $\widehat{\mathbb C}=\mathbb C\cup\{\infty\}$.
- [Rational Functions](../../../../../AlgebraicGeometry/not-yet-classified/regular-singular-connections/rational-functions.md)
- [Finite Local Ring](../../../../../AlgebraicGeometry/not-yet-classified/regular-singular-connections/finite-local-ring.md): a rational function has no pole at a finite point precisely when it is regular there.
- [Infinity Local Ring](../../../../../AlgebraicGeometry/not-yet-classified/regular-singular-connections/infinity-local-ring.md): regularity is also required at infinity if infinity is not an allowed pole.
- [Extended supremum norm on a set](../../../../sequences-and-series/convergence/normal-convergence-of-series-of-functions/sup-norm-on.md): uniform error on $K$ is measured by the supremum of the modulus of the difference.

## Proof depends on

- [A compact set has an admissible finite grid inside an open neighborhood](../../../../not-yet-classified/admissible-grid/part-04/exists-is-admissible-for-with-region-sub.md): the compact set can be surrounded by a polygonal cycle in the given neighborhood, with index one on the compact set.
- [Claim 3 in the proof of Cauchy's integral formula: $h \equiv 0$, so the formula holds](../../the-general-cauchy-theorem-and-integral-formula/curve-integral-dslope-eq-zero-and-cauchy.md): the winding-number Cauchy evaluation applied along the polygonal cycle.

## Expansion

Attach the uniform Riemann-sum approximation to the Cauchy integral on the polygonal cycle separated from $K$, as used in the proof of Lemma 5.2.9 (pp. 14–15).

## Sources

- Robert B. Ash and W. P. Novinger, *Complex Variables*, second edition (authors’ 2004 electronic text), chapter 5, §5.2, Lemma 5.2.9, p. 13; proof on pp. 14–15. [Original chapter on Ash’s Illinois faculty site](https://faculty.math.illinois.edu/~r-ash/CV/CV5.pdf); [copy read: Internet Archive capture of 3 October 2022](https://web.archive.org/web/20221003090304id_/https://faculty.math.illinois.edu/~r-ash/CV/CV5.pdf).

## Related topics

- [Runge's theorem](../../../../approximation-theory/runge.md): no location is specified for poles outside the compact set in this form.
