# BHV Fréchet variance is C1 on orthant interiors

This page concerns how smooth the Fréchet variance function of a finite set of trees in BHV tree space is, as a function of the edge lengths inside one maximal orthant. This matters for gradient-based methods that compute the Fréchet mean.

Let $\mathcal{T}_n$ be BHV tree space with geodesic metric $d$ and let $T^1,\dots,T^r \in \mathcal{T}_n$. Here $\mathcal{T}_n$ is the space of phylogenetic $n$-trees of Billera, Holmes and Vogtmann. These are trees whose leaves are labelled $0,1,\dots,n$, whose interior vertices have degree at least 3, and whose edges carry nonnegative lengths. A tree with edge set $\mathcal{E}$ is the vector of its edge lengths in the orthant $\mathcal{O}(\mathcal{E}) = \mathbb{R}_{\ge 0}^{\mathcal{E}}$, and these orthants are glued along common faces. The **maximal orthants** are the $(2n-1)$-dimensional ones. The distance $d(X,T)$ is the infimum of the Euclidean lengths of paths from $X$ to $T$. The length of a path is the sum of its Euclidean lengths in the maximal orthants.

The **Fréchet variance function** is

$$
S(X) = \frac1r \sum_{\ell=1}^r d(X,T^\ell)^2.
$$

On a maximal orthant $\mathcal{O}$ with edge set $\mathcal{E}$, a point $X$ has the coordinates $x = (x_e)_{e \in \mathcal{E}}$, which are its edge lengths. The **interior** of $\mathcal{O}$ is the set of its points with all $x_e > 0$. $S$ is continuously differentiable there when, as a function of $x$, its partial derivatives exist and are continuous.

**Theorem.** $S$ is continuously differentiable on the interior of every maximal orthant $\mathcal{O}$ of $\mathcal{T}_n$.

## Expansion

The interior of a maximal orthant is cut into cells on which $S$ has a fixed algebraic formula. Adjacent cells agree to first order along common faces inside an orthant interior.

## Sources

- Ezra Miller, Megan Owen, J. Scott Provan, "Polyhedral computational geometry for averaging metric phylogenetic trees", arXiv (2012); Advances in Applied Mathematics (2015). Theorem 2.2. <https://doi.org/10.48550/arXiv.1211.7046>. Published version: Advances in Applied Mathematics 68 (2015), 51–91, <https://doi.org/10.1016/j.aam.2015.04.002>; the locator above refers to the arXiv version.
