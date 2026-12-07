# First-order condition for the squared BHV mean

This page asks what a gradient condition in squared edge-length coordinates says about the Fréchet mean of a finite set of trees in BHV tree space. It also asks when such a condition identifies the mean.

Let $\mathcal{T}_n$ be BHV tree space with geodesic metric $d$ and let $T^1,\dots,T^r \in \mathcal{T}_n$. Here $\mathcal{T}_n$ is the space of phylogenetic $n$-trees of Billera, Holmes and Vogtmann. These are trees whose leaves are labelled $0,1,\dots,n$, whose interior vertices have degree at least 3, and whose edges carry nonnegative lengths. A tree with edge set $\mathcal{E}$ is the vector of its edge lengths in the orthant $\mathcal{O}(\mathcal{E}) = \mathbb{R}_{\ge 0}^{\mathcal{E}}$, and these orthants are glued along common faces. The **maximal orthants** are the $(2n-1)$-dimensional ones. The distance $d(X,T)$ is the infimum of the Euclidean lengths of paths from $X$ to $T$. The length of a path is the sum of its Euclidean lengths in the maximal orthants.

The **Fréchet variance function** and **mean** are

$$
S(X) = \frac1r \sum_{\ell=1}^r d(X,T^\ell)^2, \qquad \overline{T} = \arg\min_{X \in \mathcal{T}_n} S(X).
$$

The **squaring map** sends a tree with edge lengths $x_e$ to the point with coordinates $\xi_e = x_e^2$. The squared-coordinate function is $S^2(\xi) = S(\sqrt{\xi}\,)$, where $(\sqrt{\xi}\,)_e = \sqrt{\xi_e}$. The **squared image** $\overline{\mathcal{X}}$ of the mean is the image of $\overline{T}$ under the squaring map. Its orthant $\mathcal{O}(\overline{\mathcal{X}})$ is the orthant whose coordinates are the edges of positive length of $\overline{T}$. $\nabla S^2(\overline{\mathcal{X}})$ is the vector of partial derivatives $\partial S^2/\partial \xi_e$ at $\overline{\mathcal{X}}$ for the coordinates $\xi_e$ of that orthant. The interior of a maximal orthant is the set of its points with all coordinates positive. The condition is sufficient there when every point of that interior where the gradient is zero is the squared image of the mean.

**Theorem.** The squared image $\overline{\mathcal{X}}$ of the mean satisfies $\nabla S^2(\overline{\mathcal{X}}) = 0$ on its orthant; if $\overline{\mathcal{X}}$ lies in the interior of a maximal orthant, this condition is also sufficient.

## Sources

- Ezra Miller, Megan Owen, J. Scott Provan, "Polyhedral computational geometry for averaging metric phylogenetic trees", arXiv (2012); Advances in Applied Mathematics (2015). Corollary 4.2. <https://doi.org/10.48550/arXiv.1211.7046>. Published version: Advances in Applied Mathematics 68 (2015), 51–91, <https://doi.org/10.1016/j.aam.2015.04.002>; the locator above refers to the arXiv version.
