# ML degree of the star-tree BMT model

This page concerns maximum-likelihood estimation in the Brownian motion tree model of a star tree, which is a phylogenetic tree with one internal node. It asks how many complex critical points the log-likelihood has on this model for generic data. That number is the model's ML degree.

**Model.** Let $\mathcal{T}$ be a rooted phylogenetic tree with leaves $1,\ldots,n$ and nonnegative edge lengths $t_e$. The *Brownian motion tree (BMT) model* is the Gaussian model of trait values at the leaves under Brownian motion along $\mathcal{T}$: the covariance matrix $\Sigma$ has

$$\Sigma_{ij} = \sum_{e \in \mathrm{path}(\rho,\ \mathrm{mrca}(i,j))} t_e ,$$

the length shared by the root-to-leaf paths of $i$ and $j$. Here $\rho$ is the root, and $\mathrm{mrca}(i,j)$ is the most recent common ancestor of $i$ and $j$, which is the leaf $i$ itself when $i = j$. Equivalently one adds the root as an extra leaf $0$ and parametrizes the concentration matrix $K = \Sigma^{-1}$ by edge parameters $\theta_e$. For data $\mathbf{u}_1,\ldots,\mathbf{u}_m \in \mathbb{R}^n$ the sample covariance is $S = \frac{1}{m}\sum_{j=1}^m \mathbf{u}_j\mathbf{u}_j^{T}$. The *ML degree* is the number of complex critical points, counted with multiplicity, of the log-likelihood $\ell(K\mid S) = \log\det K - \operatorname{tr}(SK)$ on the model for a generic sample covariance $S$.

**Star tree.** The star tree with $n+1$ leaves has leaves $0,1,\ldots,n$, with leaf $0$ the root, and exactly one internal node $x$. The parameter of the edge $\{i,x\}$ is $\theta_i$. In these parameters $K$ is the $n\times n$ matrix with entries $k_{ij} = -\theta_i\theta_j$ for $i \ne j$ and $k_{ii} = \theta_i\sum_{j=0,\,j\ne i}^{n}\theta_j$.

**Theorem.** The ML degree of the BMT model on the star tree with $n+1$ leaves (root included as leaf $0$) is

$$2^{n+1} - 2(n+1) - 1 .$$

## Expansion

The path map sends the edge parameters to the products $p_{ij}$ of the edge parameters along the path between leaves $i$ and $j$. It is $2^{\#\mathrm{internal}}$-to-one, where $\#\mathrm{internal}$ is the number of internal nodes, so critical points can be counted in $\theta$ coordinates and divided by that factor, which is $2$ here. For the star tree the score equations are counted by a Bézout bound minus the solutions at infinity and on coordinate hyperplanes, whose multiplicities are computed by standard monomials in local rings, leaving $2^{n+1}-2(n+1)-1$.

## Sources

- Jane Ivy Coons, Shelby Cox, Aida Maraj and Ikenna Nometa, "ML degrees of Brownian motion tree models: Star trees and root invariance", Journal of Symbolic Computation 132 (2026), 102482, <https://doi.org/10.1016/j.jsc.2025.102482>; numbering as in arXiv:2402.10322: Theorem 1.2.
