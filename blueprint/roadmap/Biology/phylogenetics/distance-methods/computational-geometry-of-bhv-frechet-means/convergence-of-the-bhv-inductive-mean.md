# Convergence of the BHV inductive mean

This page concerns Sturm's inductive mean. This is a random sequence of trees in BHV tree space, built by steps along geodesics toward trees sampled from a finite set. The question is what this sequence converges to.

Let $\mathcal{T}_n$ be BHV tree space with geodesic metric $d$ and let $T^1,\dots,T^r \in \mathcal{T}_n$. Here $\mathcal{T}_n$ is the space of phylogenetic $n$-trees of Billera, Holmes and Vogtmann. These are trees whose leaves are labelled $0,1,\dots,n$, whose interior vertices have degree at least 3, and whose edges carry nonnegative lengths. A tree with edge set $\mathcal{E}$ is the vector of its edge lengths in the orthant $\mathcal{O}(\mathcal{E}) = \mathbb{R}_{\ge 0}^{\mathcal{E}}$, and these orthants are glued along common faces. The distance $d(X,T)$ is the infimum of the Euclidean lengths of paths from $X$ to $T$. The length of a path is the sum of its Euclidean lengths in the $(2n-1)$-dimensional orthants. $\mathcal{T}_n$ is CAT(0), so the shortest path between two points is unique. It is the **geodesic** between them.

The **Fréchet variance function** and **mean** are

$$
S(X) = \frac1r \sum_{\ell=1}^r d(X,T^\ell)^2, \qquad \overline{T} = \arg\min_{X \in \mathcal{T}_n} S(X).
$$

The geodesic from $Y$ to $Z$ is parametrized as $\gamma:[0,1]\to\mathcal{T}_n$ with $\gamma(0)=Y$, $\gamma(1)=Z$ and $d(\gamma(t),\gamma(t')) = |t-t'|\,d(Y,Z)$. The point at fraction $t$ along it is $\gamma(t)$. The points $\mu_1,\mu_2,\dots$ below are the **inductive mean values**. "Almost surely" means with probability $1$.

**Theorem.** Let $X^1,X^2,\dots$ be drawn independently and uniformly from $\{T^1,\dots,T^r\}$. Set $\mu_1 = X^1$ and let $\mu_\ell$ be the point at fraction $1/\ell$ along the geodesic from $\mu_{\ell-1}$ to $X^\ell$. Then $\mu_\ell \to \overline{T}$ almost surely.

## Expansion

This is Sturm's law of large numbers for barycentres in global NPC spaces, made effective by the polynomial-time geodesic algorithm.

## Sources

- Ezra Miller, Megan Owen, J. Scott Provan, "Polyhedral computational geometry for averaging metric phylogenetic trees", arXiv (2012); Advances in Applied Mathematics (2015). Theorem 2.4. <https://doi.org/10.48550/arXiv.1211.7046>. Published version: Advances in Applied Mathematics 68 (2015), 51–91, <https://doi.org/10.1016/j.aam.2015.04.002>; the locator above refers to the arXiv version.
