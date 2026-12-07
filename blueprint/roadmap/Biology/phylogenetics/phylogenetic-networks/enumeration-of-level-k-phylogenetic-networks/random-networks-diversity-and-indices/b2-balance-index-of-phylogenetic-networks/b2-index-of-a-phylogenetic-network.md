# B2 index of a phylogenetic network

This page defines the $B_2$ balance index of a finite rooted phylogenetic network. The index measures balance through the leaf at which a random walk that follows the edges away from the root stops.

**Definition.** Let $G$ be a finite rooted phylogenetic network (a rooted directed acyclic graph whose sinks are the leaves $\mathcal{L}(G)$). The *directed random walk* on $G$ starts at the root and at each step moves to a uniformly chosen child of its current vertex until it reaches a leaf. Writing $p_\ell$ for the probability that it ends at leaf $\ell$, the $B_2$ index of $G$ is the Shannon entropy (in bits) of this exit distribution,

$$B_2(G) = -\sum_{\ell \in \mathcal{L}(G)} p_\ell \log_2 p_\ell .$$

## Expansion

Larger $B_2$ means more balanced: the maximum $\log_2 n$ on $n$ leaves is attained when the walk is uniform on leaves.

## Sources

- François Bienvenu, Jean-Jil Duchamps, Michael Fuchs and Tsan-Cheng Yu, "The $B_2$ index of galled trees", Advances in Applied Probability (2026), 1–44, <https://doi.org/10.1017/apr.2026.10070>; numbering as in arXiv:2407.19454v2: Definition 1.2.
