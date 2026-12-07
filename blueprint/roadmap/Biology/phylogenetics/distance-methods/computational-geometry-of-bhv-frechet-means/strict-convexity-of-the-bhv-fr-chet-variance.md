# Strict convexity of the BHV Fréchet variance

This page concerns the Fréchet variance function of a finite set of trees in Billera–Holmes–Vogtmann (BHV) tree space. It asks how this function behaves along geodesics, and what that means for its minimizer, the Fréchet mean.

Let $\mathcal{T}_n$ be BHV tree space with geodesic metric $d$ and let $T^1,\dots,T^r \in \mathcal{T}_n$. Here $\mathcal{T}_n$ is the space of phylogenetic $n$-trees of Billera, Holmes and Vogtmann. These are trees whose leaves are labelled $0,1,\dots,n$, whose interior vertices have degree at least 3, and whose edges carry nonnegative lengths. A tree with edge set $\mathcal{E}$ is the vector of its edge lengths in the orthant $\mathcal{O}(\mathcal{E}) = \mathbb{R}_{\ge 0}^{\mathcal{E}}$, and these orthants are glued along common faces. The distance $d(X,T)$ is the infimum of the Euclidean lengths of paths from $X$ to $T$. The length of a path is the sum of its Euclidean lengths in the $(2n-1)$-dimensional orthants. $\mathcal{T}_n$ is CAT(0), so the shortest path between two points is unique. It is the **geodesic** between them.

The **Fréchet variance function** and **mean** are

$$
S(X) = \frac1r \sum_{\ell=1}^r d(X,T^\ell)^2, \qquad \overline{T} = \arg\min_{X \in \mathcal{T}_n} S(X).
$$

$S$ is **strictly convex along geodesics** when, for every geodesic $\gamma:[0,1]\to\mathcal{T}_n$ between two distinct points, the function $t \mapsto S(\gamma(t))$ is strictly convex on $[0,1]$.

**Proposition.** $S$ is strictly convex along geodesics of $\mathcal{T}_n$; consequently the mean $\overline{T}$ exists, is unique, and is the unique local minimum of $S$.

## Expansion

This holds in any CAT(0) space: $d(\cdot,T)^2$ is $2$-uniformly convex along geodesics.

## Sources

- Ezra Miller, Megan Owen, J. Scott Provan, "Polyhedral computational geometry for averaging metric phylogenetic trees", arXiv (2012); Advances in Applied Mathematics (2015). Proposition 2.1. <https://doi.org/10.48550/arXiv.1211.7046>. Published version: Advances in Applied Mathematics 68 (2015), 51–91, <https://doi.org/10.1016/j.aam.2015.04.002>; the locator above refers to the arXiv version.
