# Closed-form asymptotics of normal networks

This page is about the number of normal phylogenetic networks with a fixed number of reticulation vertices as the number of labelled leaves grows. It asks for the first-order asymptotics of this number with an explicit constant.

A rooted binary phylogenetic network on $\ell$ labelled leaves is a directed acyclic graph without double edges having a root (indegree $0$, outdegree $1$), leaves (indegree $1$, outdegree $0$), tree vertices (indegree $1$, outdegree $2$) and reticulation vertices (indegree $2$, outdegree $1$). It is **tree-child** if every non-leaf vertex has a child that is not a reticulation vertex, and **normal** if moreover the two parents of each reticulation vertex are incomparable in the ancestor relation. Let $\mathrm{TC}_{\ell,k}$ and $N_{\ell,k}$ be the numbers of tree-child and normal networks with $\ell$ leaves and $k$ reticulation vertices, and let $e$ be the base of the natural logarithm.

**Theorem.** For fixed $k$ and $\ell \to \infty$, $N_{\ell,k} \sim \frac{2^{k-1} \sqrt{2}}{k!} \bigl( \frac{2}{e} \bigr)^{\ell} \ell^{\ell + 2k - 1}$.

## Expansion

Normal networks are asymptotically all tree-child networks with $k$ reticulations: for fixed $k$ and $\ell \to \infty$, $\mathrm{TC}_{\ell,k} \sim N_{\ell,k}$. So the closed-form asymptotics of $\mathrm{TC}_{\ell,k}$ carry over to $N_{\ell,k}$.

## Sources

- Michael Fuchs, En-Yu Huang, Guan-Ru Yu, "Counting phylogenetic networks with few reticulation vertices: A second approach", Discrete Applied Mathematics 320 (2022), 140–149, <https://doi.org/10.1016/j.dam.2022.03.026>. Published version of arXiv:2104.07842, cited next; locators there refer to the arXiv version.
- Michael Fuchs, En-Yu Huang, Guan-Ru Yu, "Counting Phylogenetic Networks with Few Reticulation Vertices: A Second Approach", arXiv (2021). Corollary 2 (Section 1). <https://doi.org/10.48550/arXiv.2104.07842>
