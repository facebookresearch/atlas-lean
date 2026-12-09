# Lambda-uniform distribution over spanning trees

This page defines a family of probability distributions on the spanning trees of a connected graph, one for each positive weighting of its edges, where a tree's probability is governed by the weights of the edges it contains.

Let $G=(V,E)$ be connected and let $\mathcal{T}$ be its set of spanning trees. Here $\mathbb{R}_{> 0}^{E}$ is the set of vectors of positive reals indexed by the edges of $G$, and $\lambda_e$ is the entry of $\lambda$ at the edge $e$.

**Definition.** For $\lambda \in \mathbb{R}_{> 0}^{E}$ the $\lambda$-uniform distribution is
$$\mu_\lambda(T)=\frac{\prod_{e \in T}\lambda_e}{\sum_{T' \in \mathcal{T}}\prod_{e \in T'}\lambda_e}, \qquad T \in \mathcal{T}.$$

## Depends on

None.

## Proof depends on

None.

## Sources

- Arash Asadpour, Michel X. Goemans, Aleksander Madry, Shayan Oveis Gharan, Amin Saberi, "An O(log n/log log n)-Approximation Algorithm for the Asymmetric Traveling Salesman Problem", Operations Research (2017). Section 3 ($\lambda$-random spanning trees).
- Mohit Singh, Nisheeth K. Vishnoi, "Entropy, Optimization and Counting", STOC (2014), arXiv:1304.8108. Section 2 (definition of the product distribution $p^{\lambda}$).
