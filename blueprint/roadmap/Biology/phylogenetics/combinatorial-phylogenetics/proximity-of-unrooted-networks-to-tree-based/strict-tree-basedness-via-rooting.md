# Strict tree-basedness via rooting

This page relates strict tree-basedness of an unrooted phylogenetic network to the rooted networks you get when you place a root at the midpoint of an edge and orient all edges. It asks when such a rooting gives a strictly tree-based rooted network.

**Setting.** An unrooted phylogenetic network $N$ on leaf set $X$ is a connected graph whose leaves are labelled by $X$ and whose interior vertices have degree at least three. $N$ is *strictly tree-based* if it has a spanning tree that contains all edges of $N$ incident to vertices of degree greater than $3$. To root $N$ at the midpoint of an edge, subdivide that edge with a new vertex, the root. A *rooted phylogenetic network* is an acyclic digraph with these vertices:
- a root of in-degree $0$ and out-degree at least $1$;
- leaves of in-degree $1$ and out-degree $0$;
- internal vertices that have either in-degree $1$ and out-degree at least $2$, or out-degree $1$ and in-degree at least $2$.

A rooted phylogenetic network is *strictly tree-based* if you can get it from a base tree in two steps. First, add attachment points, which are vertices of in-degree and out-degree $1$, to arcs of the tree. Second, connect additional arcs only between attachment points, so that the network stays acyclic. It is *phylogenetically strictly tree-based* if it is strictly tree-based and has a spanning tree whose root has degree greater than $1$.

**Theorem.** For unrooted phylogenetic networks $N$ on $X$, the analogous statement holds for strictly tree-based networks: $N$ is strictly tree-based iff it can be rooted at the midpoint of an edge and oriented to give a rooted phylogenetic network $N^r$ that is phylogenetically strictly tree-based.

## Sources

- Mareike Fischer and Andrew Francis, "How tree-based is my network? Proximity measures for unrooted phylogenetic networks", arXiv:1906.06163 (2019), Theorem 6.5, <https://doi.org/10.48550/arXiv.1906.06163>.
