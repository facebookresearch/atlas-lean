# Edge-addition measure bounded by leaf measure

This page looks at the number of edges that must be added to a proper unrooted phylogenetic network to make it tree-based. It asks how this count compares with the minimum number of non-taxon leaves of a spanning tree of the network.

**Setting.** An unrooted phylogenetic network $N$ on leaf set $X$, $|X|\ge2$, is a connected graph whose leaves are labelled by $X$ and whose interior vertices have degree at least three. $V^1(T)$ is the set of degree-$1$ vertices (leaves) of a graph $T$. $N$ is *proper* if every connected component left after removing a cut edge or a cut vertex of $N$ contains a leaf. $N$ is *tree-based* if it has a spanning tree whose leaves are exactly $X$ (a support tree). Let $\ell(N)=\min\{|V^1(T)\setminus X|: T\text{ a spanning tree of }N\}$, the minimum number of non-taxon leaves of a spanning tree. An edge is added to $N$ by choosing two edges, subdividing each with a new vertex and joining these two new vertices by a new edge. The edge-addition measure $e(N)$ is the minimal number of additional edges that must be added to $N$ in this way to make it tree-based.

**Theorem.** For proper $N$ with $|X|\ge2$, the edge-addition measure satisfies $\tfrac12\ell(N)\le e(N)\le\ell(N)$.

## Sources

- Mareike Fischer and Andrew Francis, "How tree-based is my network? Proximity measures for unrooted phylogenetic networks", arXiv:1906.06163 (2019), Theorem 4.6, <https://doi.org/10.48550/arXiv.1906.06163>.
