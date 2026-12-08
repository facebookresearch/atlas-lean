# Tree-basedness via rooting and orientation

This page relates tree-basedness of an unrooted phylogenetic network to the rooted networks you get when you place a root at the midpoint of an edge and orient all edges. It asks when such a rooting gives a tree-based rooted network.

**Setting.** An unrooted phylogenetic network $N$ on leaf set $X$ is a connected graph whose leaves are labelled by $X$ and whose interior vertices have degree at least three. $N$ is *tree-based* if it has a spanning tree whose leaves are exactly $X$ (a support tree). To root $N$ at the midpoint of an edge, subdivide that edge with a new vertex, the root. A *rooted phylogenetic network* is an acyclic digraph with these vertices:
- a root of in-degree $0$ and out-degree at least $1$;
- leaves of in-degree $1$ and out-degree $0$;
- internal vertices that have either in-degree $1$ and out-degree at least $2$, or out-degree $1$ and in-degree at least $2$.

A *degenerate* network is an acyclic digraph of the same kind that may also have internal vertices whose in-degree and out-degree are both greater than $1$. A rooted network, degenerate or not, is *tree-based* if it has a spanning tree whose leaf set is $X$. It is *phylogenetically tree-based* if it has such a support tree whose root has out-degree at least $2$.

**Theorem.** An unrooted network is tree-based iff it can be rooted at the midpoint of an edge and oriented to give a (possibly degenerate) rooted network that is phylogenetically tree-based.

## Sources

- Mareike Fischer and Andrew Francis, "How tree-based is my network? Proximity measures for unrooted phylogenetic networks", arXiv:1906.06163 (2019), Theorem 6.3, <https://doi.org/10.48550/arXiv.1906.06163>.
