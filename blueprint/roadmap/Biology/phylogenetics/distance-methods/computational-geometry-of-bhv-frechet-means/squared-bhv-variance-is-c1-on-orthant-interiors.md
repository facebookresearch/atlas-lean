# Squared BHV variance is C1 on orthant interiors

This page concerns how smooth the Fréchet variance function of a finite set of trees in BHV tree space is after a change to squared edge lengths as coordinates. The question is asked inside one maximal orthant.

Let $\mathcal{T}_n$ be BHV tree space with geodesic metric $d$ and let $T^1,\dots,T^r \in \mathcal{T}_n$. Here $\mathcal{T}_n$ is the space of phylogenetic $n$-trees of Billera, Holmes and Vogtmann. These are trees whose leaves are labelled $0,1,\dots,n$, whose interior vertices have degree at least 3, and whose edges carry nonnegative lengths. A tree with edge set $\mathcal{E}$ is the vector of its edge lengths in the orthant $\mathcal{O}(\mathcal{E}) = \mathbb{R}_{\ge 0}^{\mathcal{E}}$, and these orthants are glued along common faces. The **maximal orthants** are the $(2n-1)$-dimensional ones. The distance $d(X,T)$ is the infimum of the Euclidean lengths of paths from $X$ to $T$. The length of a path is the sum of its Euclidean lengths in the maximal orthants.

The **Fréchet variance function** is

$$
S(X) = \frac1r \sum_{\ell=1}^r d(X,T^\ell)^2.
$$

The **squaring map** sends a tree with edge lengths $x_e$ to the point with coordinates $\xi_e = x_e^2$, the squared edge lengths. The image of $\mathcal{T}_n$ is the squared tree space $\mathcal{T}_n^2$, made of the same orthants. The **squared-coordinate function** is the pullback of $S$ (not the square of $S$):

$$
S^2(\xi) = S(\sqrt{\xi}\,), \qquad (\sqrt{\xi}\,)_e = \sqrt{\xi_e}.
$$

The interior of a maximal orthant is the set of its points with all coordinates positive. $S^2$ is continuously differentiable there when its partial derivatives in the $\xi_e$ exist and are continuous.

**Theorem.** The squared-coordinate function $S^2$ is continuously differentiable on the interior of each maximal orthant.

## Sources

- Ezra Miller, Megan Owen, J. Scott Provan, "Polyhedral computational geometry for averaging metric phylogenetic trees", arXiv (2012); Advances in Applied Mathematics (2015). Corollary 4.1. <https://doi.org/10.48550/arXiv.1211.7046>. Published version: Advances in Applied Mathematics 68 (2015), 51–91, <https://doi.org/10.1016/j.aam.2015.04.002>; the locator above refers to the arXiv version.
