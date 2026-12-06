# Kolmogorov–Smirnov distance between Betti curves of two graph filtrations

Let $\mathcal X^1=(V,w^1)$ and $\mathcal X^2=(V,w^2)$ be weighted complete graphs on the same set $V$ of $p\ge1$ nodes, each with pairwise distinct positive weights, and let $\mathcal X^1_\epsilon$ and $\mathcal X^2_\epsilon$ be their binary networks, as in the [graph filtration](graph-filtration-of-a-weighted-complete-graph.md). For $j\in\{0,1\}$, the **Kolmogorov–Smirnov distance** between their $\beta_j$ curves is

$$
D_{KS}(\mathcal X^1,\mathcal X^2)=\sup_{\epsilon\ge0}\bigl|\beta_j(\mathcal X^1_\epsilon)-\beta_j(\mathcal X^2_\epsilon)\bigr| .
$$

Let $W$ be the finite set consisting of $0$ and all edge weights of $\mathcal X^1$ and of $\mathcal X^2$. Then

$$
D_{KS}(\mathcal X^1,\mathcal X^2)=\max_{t\in W}\bigl|\beta_j(\mathcal X^1_t)-\beta_j(\mathcal X^2_t)\bigr| ,
$$

so the supremum is attained.

## Depends on

- [Graph filtration of a weighted complete graph](graph-filtration-of-a-weighted-complete-graph.md)

## Proof depends on

None.

## Expansion

This is a derived proof, not part of the statement. List $W$ as $t_0=0<t_1<\dots<t_r$. An edge of weight $u$ belongs to $\mathcal X^i_\epsilon$ exactly when $\epsilon<u$. So for $\epsilon$ in $[t_{s-1},t_s)$ the graph $\mathcal X^i_\epsilon$ equals $\mathcal X^i_{t_{s-1}}$, and for $\epsilon\ge t_r$ it equals $\mathcal X^i_{t_r}$, which has no edges. Both Betti curves are therefore constant on each of these intervals, and the supremum over $\epsilon\ge0$ is the maximum over $W$.

Both sources state this identity for a grid of “all the sorted edge weights”. Here the grid contains both graphs’ weights; using only one graph’s weights can miss the supremum. For three nodes with weights $3,4,5$ in $\mathcal X^1$ and $2,6,7$ in $\mathcal X^2$, the $\beta_1$ curves differ by one on $[2,3)$, but they agree at $0$ and at each weight of $\mathcal X^1$.

The 2017 source counts lattice paths under an assumption of equally likely interleavings (Section 4, proof of Theorem 2); the 2019 source cites that argument. No probability model is assumed in the deterministic identity above.

## Sources

- M. K. Chung, H. Lee, A. DiChristofano, H. Ombao and V. Solo, “Exact topological inference of the resting-state brain networks in twins”, *Network Neuroscience* 3(3) (2019), 674–694, <https://doi.org/10.1162/netn_a_00091> (PMC6663192): section “Kolmogorov–Smirnov distance”, the definitions of $D_{KS}$ and its discretization $D_q$ and the identity $D_{KS}=D_q$ when the filtration values run through all the sorted edge weights; section “Graph filtration”, Definition 1.
- M. K. Chung, V. Vilalta-Gil, H. Lee, P. J. Rathouz, B. B. Lahey and D. H. Zald, “Exact topological inference for paired brain networks via persistent homology”, *Information Processing in Medical Imaging* (IPMI 2017), Lecture Notes in Computer Science 10265, 299–310, <https://doi.org/10.1007/978-3-319-59050-9_24> (author manuscript PMC5654491): Section 3, “Distance between networks”, the distance between two graph filtrations, its discretization $D_q$ and the same identity, for filtrations indexed by $[0,1]$.
