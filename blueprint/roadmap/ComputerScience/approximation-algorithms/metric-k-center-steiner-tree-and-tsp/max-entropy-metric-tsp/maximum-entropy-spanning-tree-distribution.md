# Maximum-entropy spanning tree distribution

This page defines, for a prescribed vector of edge probabilities in the spanning tree polytope of a connected graph, the distributions over spanning trees that have those edge probabilities and are as random as possible in the sense of Shannon entropy.

Let $G=(V,E)$ be connected and let $\mathcal{T}$ be its set of spanning trees. $P_{\mathrm{ST}}(G)$ is the spanning tree polytope of $G$, the convex hull in $\mathbb{R}^{E}$ of the indicator vectors of the spanning trees, and its relative interior is its interior taken within its affine hull. A distribution $\mu$ assigns to each $T \in \mathcal{T}$ a number $\mu(T)$, $\log$ is the natural logarithm (with $0\log 0=0$), and $z_e$ is the entry of $z$ at the edge $e$, the marginal probability that the tree contains $e$.

**Definition.** For a point $z$ in the relative interior of $P_{\mathrm{ST}}(G)$, a maximum-entropy distribution with marginals $z$ is an optimal solution of
$$\max\Big\{-\sum_{T \in \mathcal{T}}\mu(T)\log\mu(T) : \mu \ge 0,\ \sum_{T}\mu(T)=1,\ \sum_{T \ni e}\mu(T)=z_e\ \forall e \in E\Big\}.$$

## Depends on

- [Spanning tree polytope of a connected graph](spanning-tree-polytope.md)

## Proof depends on

None.

## Sources

- Arash Asadpour, Michel X. Goemans, Aleksander Madry, Shayan Oveis Gharan, Amin Saberi, "An O(log n/log log n)-Approximation Algorithm for the Asymmetric Traveling Salesman Problem", Operations Research (2017). Section 3 (maximum entropy distribution over spanning trees).
- Mohit Singh, Nisheeth K. Vishnoi, "Entropy, Optimization and Counting", STOC (2014), arXiv:1304.8108. Section 2 (Max-Entropy Program, Figure 1).
