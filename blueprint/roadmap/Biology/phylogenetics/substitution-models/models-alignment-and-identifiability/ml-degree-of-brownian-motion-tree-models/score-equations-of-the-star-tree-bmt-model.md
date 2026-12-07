# Score equations of the star-tree BMT model

This page concerns maximum-likelihood estimation in the Brownian motion tree model on a star tree, written in the edge parameters of the tree. It asks what explicit form the score equations take. Their solutions are the critical points of the log-likelihood, which are counted by the ML degree.

**Star tree.** The star tree with $n+1$ leaves has leaves $0,1,\ldots,n$, with leaf $0$ the root, and exactly one internal node $x$. The parameter of the edge $\{i,x\}$ is $\theta_i$. In these parameters the concentration matrix $K = \Sigma^{-1}$ of the BMT model is the $n\times n$ matrix $K(\theta)$ with entries $k_{ij} = -\theta_i\theta_j$ for $i \ne j$ and $k_{ii} = \theta_i\sum_{j=0,\,j\ne i}^{n}\theta_j$, for $i,j = 1,\ldots,n$.

**Likelihood.** Let $S = (s_{ij})_{1\le i,j\le n}$ be the sample covariance matrix $\frac{1}{m}\sum_{k=1}^m \mathbf{u}_k\mathbf{u}_k^{T}$ of data $\mathbf{u}_1,\ldots,\mathbf{u}_m \in \mathbb{R}^n$. The log-likelihood in the edge parameters is $\ell(\theta\mid S) = \log\det K(\theta) - \operatorname{tr}(SK(\theta))$. The *score equations* are $\partial\ell/\partial\theta_i = 0$ for $i = 0,\ldots,n$.

**Proposition.** On the star tree the score equations read

$$\frac{1}{\theta_i} + \frac{n-1}{\theta_0+\cdots+\theta_n} - \sum_{j\ne i} c_{ij}\theta_j = 0,\qquad i = 0,\ldots,n,$$

with $c_{0j} = c_{j0} = s_{jj}$ and $c_{ij} = s_{ii}+s_{jj}-2s_{ij}$ for $i, j > 0$.

## Sources

- Jane Ivy Coons, Shelby Cox, Aida Maraj and Ikenna Nometa, "ML degrees of Brownian motion tree models: Star trees and root invariance", Journal of Symbolic Computation 132 (2026), 102482, <https://doi.org/10.1016/j.jsc.2025.102482>; numbering as in arXiv:2402.10322: Proposition 5.2 (Section 5).
