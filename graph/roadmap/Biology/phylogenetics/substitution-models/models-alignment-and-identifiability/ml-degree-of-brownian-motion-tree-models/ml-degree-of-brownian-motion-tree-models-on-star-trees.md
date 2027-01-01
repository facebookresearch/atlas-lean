# Maximum-likelihood degree of Brownian motion tree models on star trees and root invariance

**Model.** Let $\mathcal{T}$ be a phylogenetic tree with observed leaves $1,\ldots,n$ ($n\ge 1$), an extra leaf $0$ as root $\rho$, and nonnegative edge lengths $t_e$. Each internal vertex has degree at least three. The *Brownian motion tree (BMT) model* is the Gaussian model of trait values at the observed leaves under Brownian motion along $\mathcal{T}$: the covariance matrix $\Sigma$ has

$$\Sigma_{ij} = \sum_{e \in \mathrm{path}(\rho,\ \mathrm{mrca}(i,j))} t_e ,$$

the length shared by the root-to-leaf paths of $i$ and $j$. The *ML degree* counts the distinct invertible complex critical matrices of $\ell(K\mid S)=\log\det K-\operatorname{tr}(SK)$ on the model, with $K=\Sigma^{-1}$ and variations in all complex edge lengths. The count is taken for generic symmetric sample covariance $S$, meaning on a nonempty Zariski open subset of the complex symmetric matrices.

**Path coordinates.** The concentration parametrization uses complex edge parameters $\theta_e$. Set $p_{ij}=\prod_{e\in i\leadsto j}\theta_e$ for distinct leaves, including leaf $0$. The matrix $K_{\mathcal T}(\theta)=(k_{ij})_{i,j=1}^n$ has $k_{ij}=-p_{ij}$ for $i\ne j$ and $\sum_j k_{ij}=p_{0i}$. Its image has the same Zariski closure as the concentrations of the Gaussian model.

**Theorem (star trees).** The ML degree of the BMT model on the star tree with $n+1$ leaves ($n\ge 2$, root included as leaf $0$) is

$$2^{n+1} - 2(n+1) - 1 .$$

**Theorem (root invariance).** BMT models on phylogenetic trees with the same unlabeled, unrooted topology have the same ML degree; in particular the ML degree does not depend on which leaf is the root.

**Determinant formula.** For any phylogenetic tree,

$$\det K_{\mathcal{T}}(\theta) = \Big(\prod_{e} \theta_e\Big)\prod_{v\ \mathrm{internal}}\Big(\sum_{\ell\ \mathrm{leaf}}\ \prod_{e \in v \leadsto \ell}\theta_e\Big)^{\deg(v)-2};$$

for the star tree with $n\ge 2$ this is $\prod_{i=0}^n\theta_i\,\big(\sum_{i=0}^n\theta_i\big)^{n-1}$. For any symmetric complex $S=(s_{ij})$, when each $\theta_i$ and their sum are nonzero, the score equations read

$$\frac{\partial\ell}{\partial\theta_i}=\frac{1}{\theta_i} + \frac{n-1}{\theta_0+\cdots+\theta_n} - \sum_{j\ne i} c_{ij}\theta_j = 0,\qquad i = 0,\ldots,n,$$

with $c_{0j} = c_{j0} = s_{jj}$ for $j>0$ and $c_{ij} = s_{ii}+s_{jj}-2s_{ij}$ for $i, j > 0$.

## Sources

- Jane Ivy Coons, Shelby Cox, Aida Maraj and Ikenna Nometa, "ML degrees of Brownian motion tree models: Star trees and root invariance", Journal of Symbolic Computation 132 (2026), 102482, <https://doi.org/10.1016/j.jsc.2025.102482>; numbering as in arXiv:2402.10322: Theorems 1.2 and 1.3 (star-tree ML degree; root invariance), Theorem 3.5 and Corollary 3.6, and Proposition 5.2 (star-tree score equations, Section 5).
