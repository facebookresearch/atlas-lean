# Star-tree BMT concentration determinant

This page concerns the Brownian motion tree model on a star tree, which is a phylogenetic tree with a single internal node, written in its edge parameters. It asks for the determinant of the model's concentration matrix as an explicit polynomial in these parameters. This determinant enters the log-likelihood.

**Star tree.** The star tree with $n+1$ leaves has leaves $0,1,\ldots,n$, with leaf $0$ the root, and exactly one internal node $x$. The parameter of the edge $\{i,x\}$ is $\theta_i$. In these parameters the concentration matrix $K = \Sigma^{-1}$ of the BMT model is the $n\times n$ matrix $K_{\mathcal{T}}(\theta)$ with entries $k_{ij} = -\theta_i\theta_j$ for $i \ne j$ and $k_{ii} = \theta_i\sum_{j=0,\,j\ne i}^{n}\theta_j$, for $i,j = 1,\ldots,n$.

**Proposition.** For the BMT model on the star tree with $n+1$ leaves,

$$\det K_{\mathcal{T}}(\theta) = $\prod_{i=0}^n\theta_i\,\big(\sum_{i=0}^n\theta_i\big)^{n-1}$.$$

## Sources

- Jane Ivy Coons, Shelby Cox, Aida Maraj and Ikenna Nometa, "ML degrees of Brownian motion tree models: Star trees and root invariance", Journal of Symbolic Computation 132 (2026), 102482, <https://doi.org/10.1016/j.jsc.2025.102482>; numbering as in arXiv:2402.10322: Corollary 3.6.
