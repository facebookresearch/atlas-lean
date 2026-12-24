# Kolmogorov–Smirnov distance between Betti curves of two graph filtrations

Let $\mathcal X^1=(V,w^1)$ and $\mathcal X^2=(V,w^2)$ be weighted complete graphs on the same set $V$ of $p\ge1$ nodes, each with positive weights, and let $\mathcal X^1_\epsilon$ and $\mathcal X^2_\epsilon$ be their binary networks, as in the [graph filtration](graph-filtration-of-a-weighted-complete-graph.md). For any $j\in\mathbb{N}$, the **Kolmogorov–Smirnov distance** between their $\beta_j$ curves is

$$
D_{KS}(\mathcal X^1,\mathcal X^2)=\sup_{\epsilon\ge0}\bigl|\beta_j(\mathcal X^1_\epsilon)-\beta_j(\mathcal X^2_\epsilon)\bigr| .
$$

Let $W$ be the finite set consisting of $0$ and all edge weights of $\mathcal X^1$ and of $\mathcal X^2$. Then

$$
D_{KS}(\mathcal X^1,\mathcal X^2)=\max_{t\in W}\bigl|\beta_j(\mathcal X^1_t)-\beta_j(\mathcal X^2_t)\bigr| ,
$$

so the supremum is attained.

## Sources

- M. K. Chung, H. Lee, A. DiChristofano, H. Ombao and V. Solo, “Exact topological inference of the resting-state brain networks in twins”, *Network Neuroscience* 3(3) (2019), 674–694, <https://doi.org/10.1162/netn_a_00091> (PMC6663192): section “Kolmogorov–Smirnov distance”, the definitions of $D_{KS}$ and its discretization $D_q$, the identity $D_{KS}=D_q$ when the filtration values run through all the sorted edge weights, Theorem 3 and Eq. (4); section “Graph filtration”, Definition 1.
- M. K. Chung, V. Vilalta-Gil, H. Lee, P. J. Rathouz, B. B. Lahey and D. H. Zald, “Exact topological inference for paired brain networks via persistent homology”, *Information Processing in Medical Imaging* (IPMI 2017), Lecture Notes in Computer Science 10265, 299–310, <https://doi.org/10.1007/978-3-319-59050-9_24> (author manuscript PMC5654491): Section 3, “Distance between networks”, the distance between two graph filtrations, its discretization $D_q$ and the same identity, for filtrations indexed by $[0,1]$; Section 4, “Exact topological inference”, the null hypothesis, Theorem 2 with its proof and the special cases listed after it, and Theorem 3.

The source considers pairwise distinct edge weights and degrees $j \in \{0, 1\}$; the extension to arbitrary positive off-diagonal weights and any $j \in \mathbb{N}$ is derived here.
