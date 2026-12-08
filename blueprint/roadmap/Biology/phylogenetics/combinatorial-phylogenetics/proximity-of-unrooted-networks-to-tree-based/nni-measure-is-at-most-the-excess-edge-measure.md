# NNI measure is at most the excess-edge measure

This page compares two measures of how far a proper unrooted phylogenetic network is from being tree-based. The first is the least number of NNI moves to a tree-based network. The second counts the edges of a spanning tree that lie outside the paths between taxa.

**Setting.** An unrooted phylogenetic network $N$ on leaf set $X$, $|X|\ge2$, is a connected graph whose leaves are labelled by $X$ and whose interior vertices have degree at least three. $E(T)$ is the edge set of a graph $T$. $N$ is *proper* if every connected component left after removing a cut edge or a cut vertex of $N$ contains a leaf. $N$ is *tree-based* if it has a spanning tree whose leaves are exactly $X$ (a support tree). An NNI move replaces a path $a,b,c,d$ (such that neither $\{a,c\}$ nor $\{b,d\}$ is already an edge) by the path $a,c,b,d$: the edges $\{a,b\}$ and $\{c,d\}$ are deleted and the edges $\{a,c\}$ and $\{b,d\}$ are added. $d_{NNI}(N_1,N_2)$ is the minimum number of NNI moves turning one network into the other. The NNI-based measure is $\delta_{NNI}(N)=\min\{d_{NNI}(N,N'):N'\text{ tree-based on }X\}$. For a spanning tree $T$ of $N$, $T_X$ is the subtree of $T$ formed by the union of the unique paths in $T$ between pairs of leaves in $X$. The spanning-tree measure is $m(N)=\min_T|E(T)\setminus E(T_X)|$, where $T$ ranges over spanning trees of $N$.

**Theorem.** For proper $N$ with $|X|\ge2$, the NNI-based measure $\delta_{NNI}(N)$ and the spanning-tree measure $m(N)$ satisfy $\delta_{NNI}(N)\le m(N)$.

## Sources

- Mareike Fischer and Andrew Francis, "How tree-based is my network? Proximity measures for unrooted phylogenetic networks", arXiv:1906.06163 (2019), Theorem 4.7, <https://doi.org/10.48550/arXiv.1906.06163>.
