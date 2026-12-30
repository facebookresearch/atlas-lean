# First-order condition for the squared BHV mean

This page asks what a gradient condition in squared edge-length coordinates says about the Fréchet mean of a finite set of trees in BHV tree space. It also asks when such a condition identifies the mean.

Let $\mathcal{T}_n$ be BHV tree space with [geodesic metric](../../inference-and-comparison/tree-space-and-likelihood-supertrees/tree-space/bhv-distance.md) $d$ and let $T^1,\dots,T^r \in \mathcal{T}_n$.

The **Fréchet variance function** and **mean** are

$$
S(X) = \frac1r \sum_{\ell=1}^r d(X,T^\ell)^2, \qquad \overline{T} = \arg\min_{X \in \mathcal{T}_n} S(X).
$$

The [squaring map](square.md) sends a tree with edge lengths $x_e$ to the point with coordinates $\xi_e = x_e^2$. The squared-coordinate function is $S^2(\xi) = S(\sqrt{\xi}\,)$, where $(\sqrt{\xi}\,)_e = \sqrt{\xi_e}$. The **squared image** $\overline{\mathcal{X}}$ of the mean is the image of $\overline{T}$ under the squaring map. Its orthant $\mathcal{O}(\overline{\mathcal{X}})$ is the orthant whose coordinates are the edges of positive length of $\overline{T}$. $\nabla S^2(\overline{\mathcal{X}})$ is the vector of partial derivatives $\partial S^2/\partial \xi_e$ at $\overline{\mathcal{X}}$ for the coordinates $\xi_e$ of that orthant. The interior of a maximal orthant is the set of its points with all coordinates positive. The condition is sufficient there when every point of that interior where the gradient is zero is the squared image of the mean.

**Theorem.** The squared image $\overline{\mathcal{X}}$ of the mean satisfies $\nabla S^2(\overline{\mathcal{X}}) = 0$ on its orthant; if $\overline{\mathcal{X}}$ lies in the interior of a maximal orthant, this condition is also sufficient.

## Depends on

- [Bhv Distance](../../inference-and-comparison/tree-space-and-likelihood-supertrees/tree-space/bhv-distance.md)
- [Square](square.md)
- [Strict convexity of the BHV Fréchet variance](strict-convexity-of-the-bhv-fr-chet-variance.md)

## Proof depends on

- [Strict convexity of the BHV Fréchet variance](strict-convexity-of-the-bhv-fr-chet-variance.md)
- [Squared BHV variance is C1 on orthant interiors](squared-bhv-variance-is-c1-on-orthant-interiors.md)

## Expansion

A source check of this page's definitional clauses against Miller–Owen–Provan (arXiv:1211.7046): the squaring map, the squared-coordinate function $S^2$, the squared image of the mean, its orthant and the gradient $\nabla S^2$ (Section 4, Corollary 4.2). A good expansion confirms each clause at its locator, or corrects it, before the page is marked ready.

## Sources

- Ezra Miller, Megan Owen, J. Scott Provan, "Polyhedral computational geometry for averaging metric phylogenetic trees", arXiv:1211.7046 (revised version); Advances in Applied Mathematics (2015). Section 1.1 (tree space $\mathcal T_n$), Section 2 (the mean and variance $S$), Corollary 4.2. <https://doi.org/10.48550/arXiv.1211.7046>. Published version: Advances in Applied Mathematics 68 (2015), 51–91, <https://doi.org/10.1016/j.aam.2015.04.002>; the locator above refers to the arXiv version.
