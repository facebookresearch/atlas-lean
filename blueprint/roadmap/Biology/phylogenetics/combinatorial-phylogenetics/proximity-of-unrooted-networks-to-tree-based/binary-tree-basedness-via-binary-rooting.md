# Binary tree-basedness via binary rooting

This page looks at binary unrooted phylogenetic networks, where every interior vertex has degree three. It asks whether tree-basedness of such a network matches the existence of a rooting and orientation that gives a binary rooted network with a suitable support tree.

**Setting.** An unrooted phylogenetic network $N$ on leaf set $X$ is a connected graph whose leaves are labelled by $X$ and whose interior vertices have degree at least three. It is *binary* if every interior vertex has degree exactly three. $N$ is *tree-based* if it has a spanning tree whose leaves are exactly $X$ (a support tree). To root $N$ at the midpoint of an edge, subdivide that edge with a new vertex, the root. A *rooted phylogenetic network* is an acyclic digraph with these vertices:
- a root of in-degree $0$ and out-degree at least $1$;
- leaves of in-degree $1$ and out-degree $0$;
- internal vertices that have either in-degree $1$ and out-degree at least $2$, or out-degree $1$ and in-degree at least $2$.

It is *binary* if every internal vertex has total degree three. It is *tree-based* if it has a spanning tree whose leaf set is $X$. It is *phylogenetically tree-based* if it has such a support tree whose root has out-degree at least $2$.

**Theorem.** A binary unrooted phylogenetic network $N$ on $X$ is tree-based iff it can be rooted at the midpoint of an edge and oriented to give a rooted phylogenetic network that is phylogenetically tree-based, and for binary networks the rooted network can be taken binary.

## Sources

- Mareike Fischer and Andrew Francis, "How tree-based is my network? Proximity measures for unrooted phylogenetic networks", arXiv:1906.06163 (2019), Corollary 6.4, <https://doi.org/10.48550/arXiv.1906.06163>.
