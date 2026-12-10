# Semialgebraic characterization of Brownian motion tree models

This page is about which concentration matrices come from a Brownian motion tree model with non-negative parameters. It asks for an exact description of this set by polynomial equations and inequalities in coordinates that write a concentration matrix as the reduced Laplacian of an edge-weighted complete graph.

Let $T$ be a rooted tree with leaves $1,\dots,n$ and vertex set $V$, and let $\tilde T$ be the unrooted tree obtained by attaching a new leaf $0$ at the root. In the Brownian motion tree model with non-negative parameters $\theta_v$, $v \in V$, the leaf values $(Y_1,\dots,Y_n)$ are centred Gaussian with covariances

$$
\sigma_{ij} = \sum_{v \le \operatorname{lca}(i,j)} \theta_v ,
$$

the sum running over the vertices on the path from the root to the last common ancestor $\operatorname{lca}(i,j)$ of $i$ and $j$. Let $\mathcal{L}_{T,\ge}$ be the set of covariance matrices $\Sigma = (\sigma_{ij})$ of this form with all $\theta_v \ge 0$, and let $\mathcal{L}_{T,\ge}^{-1}$ be the set of concentration matrices $K = \Sigma^{-1}$ of the model, for invertible $\Sigma \in \mathcal{L}_{T,\ge}$. For a concentration matrix $K = (\kappa_{ij})$ introduce the coordinates

$$
p_{ij} = -\kappa_{ij} \ (1 \le i < j \le n), \qquad p_{0i} = \sum_{j=1}^n \kappa_{ij} \ (1 \le i \le n),
$$

in which $K$ is the reduced Laplacian of an edge-weighted complete graph on $\{0,1,\dots,n\}$ with edge weights $p_{ij}$; here $p_{ij} = p_{ji}$. A quartet of $\tilde T$ is the unrooted four-leaf tree obtained from $\tilde T$ by restricting to four of its leaves $i,j,k,l$. It is a star quartet $ijkl$ when it has no inner edge, so that its four leaves meet at one inner vertex. It is a trivalent quartet $ij|kl$ when it has two inner vertices joined by an edge, with cherries $\{i,j\}$ and $\{k,l\}$, a cherry being a pair of leaves joined to the same inner vertex.

**Theorem.** The set $\mathcal{L}_{T,\ge}^{-1}$ of concentration matrices of the model itself is the set of positive definite $K$ with $p_{ij} \ge 0$ for all $0 \le i < j \le n$, $p_{ik}p_{jl} = p_{il}p_{jk} = p_{ij}p_{kl}$ for every star quartet $ijkl$ of $\tilde T$, and $p_{ik}p_{jl} = p_{il}p_{jk} \le p_{ij}p_{kl}$ for every trivalent quartet $ij|kl$ of $\tilde T$.

## Expansion

Via the Farris transform the covariance cone $\mathcal{L}_{T,\ge}$ is the cone of tree metrics on $\tilde T$, with $\theta_v$ the edge lengths. A trek expansion shows that $p_{ij}\det\Sigma$ is a sum of distinct monomials in the $\theta_v$, indexed by trek systems between $i$ and $j$; the binomial relations on quartets mirror the four-point condition for tree metrics, with the inequality on trivalent quartets playing the role of the four-point inequality.

## Sources

- Bernd Sturmfels, Caroline Uhler and Piotr Zwiernik, *Brownian motion tree models are toric*, arXiv:1902.09905, Theorem 2.6 (Section 2). <https://doi.org/10.48550/arXiv.1902.09905> Published version: Kybernetika (2021) 1154–1175, <https://doi.org/10.14736/kyb-2020-6-1154>.
