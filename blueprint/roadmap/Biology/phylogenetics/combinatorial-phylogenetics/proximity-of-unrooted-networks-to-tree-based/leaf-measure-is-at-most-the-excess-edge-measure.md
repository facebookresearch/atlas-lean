# Leaf measure is at most the excess-edge measure

This page compares two measures of how far a proper unrooted phylogenetic network is from being tree-based. The first is the least number of non-taxon leaves of a spanning tree. The second counts the edges of a spanning tree that lie outside the paths between taxa.

**Setting.** An unrooted phylogenetic network $N$ on leaf set $X$, $|X|\ge2$, is a connected graph whose leaves are labelled by $X$ and whose interior vertices have degree at least three. $E(T)$ is the edge set and $V^1(T)$ the set of degree-$1$ vertices (leaves) of a graph $T$. $N$ is *proper* if every connected component left after removing a cut edge or a cut vertex of $N$ contains a leaf. $N$ is *tree-based* if it has a spanning tree whose leaves are exactly $X$ (a support tree). Let $\ell(N)=\min\{|V^1(T)\setminus X|: T\text{ a spanning tree of }N\}$, the minimum number of non-taxon leaves of a spanning tree. For a spanning tree $T$ of $N$, $T_X$ is the subtree of $T$ formed by the union of the unique paths in $T$ between pairs of leaves in $X$. The spanning-tree measure is $m(N)=\min_T|E(T)\setminus E(T_X)|$, where $T$ ranges over spanning trees of $N$.

**Theorem.** For proper $N$ with $|X|\ge2$, the spanning-tree measure $m(N)$ satisfies $\ell(N)\le m(N)$.

## Sources

- Mareike Fischer and Andrew Francis, "How tree-based is my network? Proximity measures for unrooted phylogenetic networks", arXiv:1906.06163 (2019), Theorems 3.2 and 4.7 and Section 5, <https://doi.org/10.48550/arXiv.1906.06163>.
