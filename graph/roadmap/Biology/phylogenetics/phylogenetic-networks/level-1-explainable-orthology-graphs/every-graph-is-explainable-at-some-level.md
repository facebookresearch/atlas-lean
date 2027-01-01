# Every graph is explainable by a labeled network of some level

Use the definitions of networks, level-$k$ and explained graphs from [the near-cograph characterization](near-cograph-characterization-of-level-1-explainable-graphs.md). Call a graph Lev-$k$-Ex if it is explained by some $0/1$-labeled level-$k$ network.

**Theorem 3.10.** If $G = (X,E)$ has a subset $Y \subsetneq X$ such that $G - Y$ is a cograph, then $G$ is Lev-$|Y|$-Ex and is explained by a $0/1$-labeled phylogenetic lca-network with $O((|Y|+1)|X|) \subseteq O(|X|^2)$ vertices. In particular every graph is Lev-$k$-Ex for some $k \le |X|$, so explainability by unrestricted labeled networks carries no information; restricting the level is what makes orthology graphs testable.

## Depends on

- [Near-cograph characterization of level-1 explainable graphs](near-cograph-characterization-of-level-1-explainable-graphs.md)

## Expansion

A good expansion first says which condition the word "lca-network" stands for here: the page linked above defines only the 2-lca property, on pairs of leaves. It then gives pages for the steps of the construction: start from a labeled tree explaining the cograph $G - Y$ and add the vertices of $Y$ one at a time by the grafting construction (Theorem 3.9), each graft creating one new hybrid and raising the level by at most one.

## Sources

- A. Lindeberg, G. E. Scholz, N. Wieseke, M. Hellmuth, "Orthology and Near-Cographs in the Context of Phylogenetic Networks", *Algorithms for Molecular Biology* 20(1) (2025), 19, Theorems 3.9 and 3.10, <https://doi.org/10.1186/s13015-025-00285-7> (preprint arXiv:2502.08746).
