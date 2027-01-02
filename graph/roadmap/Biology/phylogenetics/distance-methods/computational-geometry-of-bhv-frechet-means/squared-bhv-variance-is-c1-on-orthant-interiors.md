# Squared BHV variance is C1 on orthant interiors

This page concerns how smooth the Fréchet variance function of a finite set of trees in BHV tree space is after a change to squared edge lengths as coordinates. The question is asked inside one maximal orthant.

Let $\mathcal{T}_n$ be BHV tree space with [geodesic metric](../../inference-and-comparison/tree-space-and-likelihood-supertrees/tree-space/bhv-distance.md) $d$ and let $T^1,\dots,T^r \in \mathcal{T}_n$.

The **Fréchet variance function** is

$$
S(X) = \frac1r \sum_{\ell=1}^r d(X,T^\ell)^2.
$$

The [squaring map](square.md) sends a tree with edge lengths $x_e$ to the point with coordinates $\xi_e = x_e^2$, the squared edge lengths. The image of $\mathcal{T}_n$ is the [squared tree space](squared-tree-space.md) $\mathcal{T}_n^2$, made of the same orthants. The **squared-coordinate function** is the pullback of $S$ (not the square of $S$):

$$
S^2(\xi) = S(\sqrt{\xi}\,), \qquad (\sqrt{\xi}\,)_e = \sqrt{\xi_e}.
$$

The interior of a maximal orthant is the set of its points with all coordinates positive. $S^2$ is continuously differentiable there when its partial derivatives in the $\xi_e$ exist and are continuous.

**Theorem.** The squared-coordinate function $S^2$ is continuously differentiable on the interior of each maximal orthant.

## Depends on

- [Bhv Distance](../../inference-and-comparison/tree-space-and-likelihood-supertrees/tree-space/bhv-distance.md)
- [Square](square.md)
- [Squared Tree Space](squared-tree-space.md)

## Proof depends on

- [BHV Fréchet variance is C1 on orthant interiors](bhv-fr-chet-variance-is-c1-on-orthant-interiors.md)

## Expansion

A source check of this page's definitional clauses against Miller–Owen–Provan (arXiv:1211.7046): the squaring map, the squared tree space and the squared-coordinate function $S^2$ (Section 4.1, Corollary 4.1). A good expansion confirms each clause at its locator, or corrects it, before the page is marked ready.

## Sources

- Ezra Miller, Megan Owen, J. Scott Provan, "Polyhedral computational geometry for averaging metric phylogenetic trees", arXiv:1211.7046 (revised version); Advances in Applied Mathematics (2015). Section 1.1 (tree space $\mathcal T_n$), Section 2 (the mean and variance $S$), Corollary 4.1. <https://doi.org/10.48550/arXiv.1211.7046>. Published version: Advances in Applied Mathematics 68 (2015), 51–91, <https://doi.org/10.1016/j.aam.2015.04.002>; the locator above refers to the arXiv version.
