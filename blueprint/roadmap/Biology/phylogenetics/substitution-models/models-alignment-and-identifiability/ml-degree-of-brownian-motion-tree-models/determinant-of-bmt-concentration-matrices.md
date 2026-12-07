# Determinant of BMT concentration matrices

This page concerns the concentration matrix of a Brownian motion tree model, written in the edge parameters of its path parametrization. It asks how the determinant of this matrix factors in terms of the tree. The answer is a weighted analogue of the Cayley–Prüfer formula, and it is used to write down the log-likelihood.

**Setting.** Let $\mathcal{T}$ be a phylogenetic tree with leaves $0,1,\ldots,n$, with leaf $0$ the root, and with a parameter $\theta_e$ on each edge $e$. For two vertices $u, w$, write $u \leadsto w$ for the set of edges on the path between them. The concentration matrix $K = \Sigma^{-1}$ of the BMT model on $\mathcal{T}$ in these parameters is the $n\times n$ matrix $K_{\mathcal{T}}(\theta)$ with entries

$$k_{ij} = -\prod_{e \in i \leadsto j}\theta_e \quad (i \ne j),\qquad k_{ii} = \sum_{t=0,\ t\ne i}^{n}\ \prod_{e \in i \leadsto t}\theta_e ,\qquad i,j = 1,\ldots,n.$$

In the formula below, $\prod_e$ runs over all edges of $\mathcal{T}$, $v$ runs over the internal nodes, and $\ell$ runs over the leaves $0,\ldots,n$. The degree $\deg(v)$ is the number of edges at $v$.

**Theorem.** For any phylogenetic tree,

$$\det K_{\mathcal{T}}(\theta) = \Big(\prod_{e} \theta_e\Big)\prod_{v\ \mathrm{internal}}\Big(\sum_{\ell\ \mathrm{leaf}}\ \prod_{e \in v \leadsto \ell}\theta_e\Big)^{\deg(v)-2}.$$

## Sources

- Jane Ivy Coons, Shelby Cox, Aida Maraj and Ikenna Nometa, "ML degrees of Brownian motion tree models: Star trees and root invariance", Journal of Symbolic Computation 132 (2026), 102482, <https://doi.org/10.1016/j.jsc.2025.102482>; numbering as in arXiv:2402.10322: Theorem 3.5.
