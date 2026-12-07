# B2 of a galled tree whose root is not in a gall

This page treats a binary galled tree whose root does not lie in a gall. It asks how the $B_2$ index of the whole network relates to the $B_2$ indices of the two galled trees that hang below the root.

Let a finite phylogenetic network be a finite rooted directed acyclic graph whose sinks are its leaves $\mathcal{L}(G)$. The *directed random walk* on $G$ starts at the root and at each step moves to a uniformly chosen child of its current vertex until it reaches a leaf. Write $p_\ell$ for the probability that it ends at leaf $\ell$. The $B_2$ index of $G$ is the Shannon entropy (in bits) of this exit distribution, $B_2(G) = -\sum_{\ell \in \mathcal{L}(G)} p_\ell \log_2 p_\ell$.

A phylogenetic network is *binary* if it is a single vertex, or if its root has out-degree 2, its leaves have in-degree 1, and every other vertex has either in-degree 1 and out-degree 2 (a tree-vertex) or in-degree 2 and out-degree 1 (a reticulation). A *binary galled tree* is a binary phylogenetic network with no multi-edge in which each biconnected component has at most one reticulation. Its *galls* are its non-trivial biconnected components. The subtrees $G_1, G_2$ of the root are the galled trees formed by each of the two children of the root together with all of its descendants.

**Proposition.** In the setting above, if the root of a binary galled tree $G$ is not in a gall and has subtrees $G_1, G_2$, then $B_2(G) = \tfrac12\big(B_2(G_1) + B_2(G_2)\big) + 1$.

## Sources

- François Bienvenu, Jean-Jil Duchamps, Michael Fuchs and Tsan-Cheng Yu, "The $B_2$ index of galled trees", Advances in Applied Probability (2026), 1–44, <https://doi.org/10.1017/apr.2026.10070>; numbering as in arXiv:2407.19454v2: the analytic-combinatorics section, first case of the root decomposition (root not in a gall), derived there from Proposition 1.3.
