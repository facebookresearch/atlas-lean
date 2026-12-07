# BHV variance formula on multivistal cells

This page concerns how the Fréchet variance function of a finite set of trees in BHV tree space can be written on the cells where the geodesics to all the sample trees keep one combinatorial type. It uses squared edge lengths as coordinates.

Let $\mathcal{T}_n$ be BHV tree space with geodesic metric $d$ and let $T^1,\dots,T^r \in \mathcal{T}_n$. Here $\mathcal{T}_n$ is the space of phylogenetic $n$-trees of Billera, Holmes and Vogtmann. These are trees whose leaves are labelled $0,1,\dots,n$, whose interior vertices have degree at least 3, and whose edges carry nonnegative lengths. A tree with edge set $\mathcal{E}$ is the vector of its edge lengths in the orthant $\mathcal{O}(\mathcal{E}) = \mathbb{R}_{\ge 0}^{\mathcal{E}}$, and these orthants are glued along common faces. The distance $d(X,T)$ is the infimum of the Euclidean lengths of paths from $X$ to $T$. The length of a path is the sum of its Euclidean lengths in the $(2n-1)$-dimensional orthants. The shortest path between two points is unique. It is the **geodesic** between them.

The **Fréchet variance function** is

$$
S(X) = \frac1r \sum_{\ell=1}^r d(X,T^\ell)^2.
$$

For a set $A$ of edges of a tree $X$, write $\|A\| = \sqrt{\sum_{e \in A} |e|_X^2}$, where $|e|_X$ is the length of $e$ in $X$. The geodesic from $X$ to a tree $T$ has a **support** $(\mathcal{A},\mathcal{B})$. This is a pair of sequences: $\mathcal{A} = (A_1,\dots,A_k)$ of sets of edges of $X$ and $\mathcal{B} = (B_1,\dots,B_k)$ of sets of edges of $T$. The support fixes the sequence of orthants that the geodesic passes through, and

$$
d(X,T) = \big\|\big(\|A_1\|+\|B_1\|,\dots,\|A_k\|+\|B_k\|\big)\big\|.
$$

Take an orthant $\mathcal{O}$ and supports $(\mathcal{A}^\ell,\mathcal{B}^\ell)$ for $\ell = 1,\dots,r$. The **premultivistal cell** they define is the set of $X \in \mathcal{O}$ whose geodesic to $T^\ell$ has support $(\mathcal{A}^\ell,\mathcal{B}^\ell)$ for every $\ell$. The **squaring map** sends a tree with edge lengths $x_e$ to the point with coordinates $\xi_e = x_e^2$. These coordinates are the **squared edge lengths**. A **multivistal cell** for $\{T^1,\dots,T^r\}$ is the image of a premultivistal cell under the squaring map. A formula is **$C^\infty$** when it is infinitely differentiable in the variables $\xi_e$.

**Theorem.** On each multivistal cell for $\{T^1,\dots,T^r\}$, $S$ has a fixed $C^\infty$ algebraic formula in the squared edge lengths.

## Expansion

On a multivistal cell each $d(X,T^\ell)$ equals the norm of a vector of $\|A_i\|+\|B_i\|$ terms whose combinatorial type is fixed, so $S$ is a fixed algebraic function. This enables a descent method that moves within cells and across their faces, alongside Sturm's stochastic algorithm.

## Sources

- Ezra Miller, Megan Owen, J. Scott Provan, "Polyhedral computational geometry for averaging metric phylogenetic trees", arXiv (2012); Advances in Applied Mathematics (2015). Abstract; the squared variance formula preceding Corollary 4.1. <https://doi.org/10.48550/arXiv.1211.7046>. Published version: Advances in Applied Mathematics 68 (2015), 51–91, <https://doi.org/10.1016/j.aam.2015.04.002>; the locators above refer to the arXiv version.
