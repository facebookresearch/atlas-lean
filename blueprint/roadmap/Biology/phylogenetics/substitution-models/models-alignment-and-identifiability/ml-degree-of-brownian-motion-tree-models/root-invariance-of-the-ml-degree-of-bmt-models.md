# Root invariance of the ML degree of BMT models

This page concerns how the ML degree of a Brownian motion tree model depends on its tree. It asks whether moving the root to another leaf, or relabeling the leaves, can change the number of complex critical points of the log-likelihood. The answer tells whether the question can be reduced to unrooted, unlabeled tree shapes.

**Model.** Let $\mathcal{T}$ be a rooted phylogenetic tree with leaves $1,\ldots,n$ and nonnegative edge lengths $t_e$. The *Brownian motion tree (BMT) model* is the Gaussian model of trait values at the leaves under Brownian motion along $\mathcal{T}$: the covariance matrix $\Sigma$ has

$$\Sigma_{ij} = \sum_{e \in \mathrm{path}(\rho,\ \mathrm{mrca}(i,j))} t_e ,$$

the length shared by the root-to-leaf paths of $i$ and $j$. Here $\rho$ is the root, and $\mathrm{mrca}(i,j)$ is the most recent common ancestor of $i$ and $j$, which is the leaf $i$ itself when $i = j$. Equivalently one adds the root as an extra leaf $0$ and parametrizes the concentration matrix $K = \Sigma^{-1}$ by edge parameters $\theta_e$. For data $\mathbf{u}_1,\ldots,\mathbf{u}_m \in \mathbb{R}^n$ the sample covariance is $S = \frac{1}{m}\sum_{j=1}^m \mathbf{u}_j\mathbf{u}_j^{T}$. The *ML degree* is the number of complex critical points, counted with multiplicity, of the log-likelihood $\ell(K\mid S) = \log\det K - \operatorname{tr}(SK)$ on the model for a generic sample covariance $S$.

**Trees.** A rooted phylogenetic tree on leaves $0,\ldots,n$ is a tree with no vertices of degree two whose edges are directed away from leaf $0$, the root. Its *unlabeled, unrooted topology* is the underlying undirected tree with the leaf labels and the choice of root forgotten.

**Theorem.** BMT models on phylogenetic trees with the same unlabeled, unrooted topology have the same ML degree; in particular the ML degree does not depend on which leaf is the root.

## Expansion

In the coordinates $p_{ij} = -k_{ij}$ ($i,j>0$) and $p_{0i} = \sum_j k_{ij}$, where $k_{ij}$ are the entries of $K$, the model is toric: $p_{ij}$ is the product of edge parameters along the path from $i$ to $j$, symmetric in all $n+1$ leaves including the root, which is why the ML degree depends only on the unrooted topology.

## Sources

- Jane Ivy Coons, Shelby Cox, Aida Maraj and Ikenna Nometa, "ML degrees of Brownian motion tree models: Star trees and root invariance", Journal of Symbolic Computation 132 (2026), 102482, <https://doi.org/10.1016/j.jsc.2025.102482>; numbering as in arXiv:2402.10322: Theorem 1.3.
