# BHV Fréchet variance is C1 on orthant interiors

This page concerns how smooth the Fréchet variance function of a finite set of trees in BHV tree space is, as a function of the edge lengths inside one maximal orthant. This matters for gradient-based methods that compute the Fréchet mean.

Let $\mathcal{T}_n$ be BHV tree space with [geodesic metric](../../inference-and-comparison/tree-space-and-likelihood-supertrees/tree-space/bhv-distance.md) $d$ and let $T^1,\dots,T^r \in \mathcal{T}_n$.

The **Fréchet variance function** is

$$
S(X) = \frac1r \sum_{\ell=1}^r d(X,T^\ell)^2.
$$

**Theorem.** $S$ is continuously differentiable on the interior of every maximal orthant $\mathcal{O}$ of $\mathcal{T}_n$.

## Depends on

- [Bhv Distance](../../inference-and-comparison/tree-space-and-likelihood-supertrees/tree-space/bhv-distance.md)

## Proof depends on

- [Polynomial-time geodesics in tree space (Owen–Provan)](../../inference-and-comparison/phylogenetic-network-identifiability-and-geometry/polynomial-time-geodesics-in-bhv-tree-space-owen-provan-gtp-algorithm.md)

## Sources

- Ezra Miller, Megan Owen, J. Scott Provan, "Polyhedral computational geometry for averaging metric phylogenetic trees", arXiv:1211.7046 (revised version); Advances in Applied Mathematics (2015). Section 1.1 (tree space $\mathcal T_n$), Section 2 (the mean and variance $S$), Theorem 2.2. <https://doi.org/10.48550/arXiv.1211.7046>. Published version: Advances in Applied Mathematics 68 (2015), 51–91, <https://doi.org/10.1016/j.aam.2015.04.002>; the locator above refers to the arXiv version.
