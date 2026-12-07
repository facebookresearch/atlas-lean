# Two-leaf level-1 tier is not CET-connected

This page looks at the smallest tier where the number of reticulations reaches its maximum: semi-directed level-1 networks on two leaves with one reticulation. It asks whether cut edge transfer (CET) moves can swap the two leaves when every intermediate network must stay level-1.

**Setting.** A *rooted binary phylogenetic network* on a leaf set $X$ is an acyclic digraph whose root has in-degree $0$ and out-degree $1$, whose leaves (out-degree $0$, in-degree $1$) are $X$, and whose other vertices are tree vertices (in/out-degree $1/2$) or reticulations ($2/1$); parallel edges are allowed. A *semi-directed* network is obtained from a rooted one (a *rooted partner*) by deleting the root, suppressing its child, and undirecting all tree edges; its reticulations are the vertices with two edges directed into them or with a loop, and $k$ denotes their number. A rooted network is **level-1** if every cycle of its underlying graph has length at least $3$ and no two cycles share a vertex; a semi-directed network is level-1 if it has a level-1 rooted partner. Level-1 networks have at most $|X|-1$ reticulations. A semi-directed network is *almost level-1* if it has an almost level-1 rooted partner (at most one $2$-cycle, all other cycles of length at least $3$, no two cycles sharing a vertex); it then has at most two $2$-cycles and no loop or at most one loop and no $2$-cycle.

A **cut edge transfer (CET)** on a semi-directed network deletes a cut edge $e=\{u,v\}$, where $u$ is not a reticulation and some rooted partner has $u$ as parent of $v$ or has $u,v$ as the two children of the root's child via cut edges, suppresses $u$, subdivides an edge of the component not containing $v$ by a new vertex $u'$, and adds the edge $\{u',v\}$. A *CET sequence* is a sequence of networks on $X$ in which each network is obtained from the previous one by one CET.

For $X=\{x_1,x_2\}$ and $k=1$, let $N_s$ be the semi-directed level-1 network obtained from the rooted level-1 network whose root's child is the source of a $3$-cycle: $N_s$ has two vertices $p$ and $v$ joined by a pair of parallel edges both directed into the reticulation $v$, with $x_1$ adjacent to $p$ and $x_2$ adjacent to $v$. Let $N_s'$ be obtained from $N_s$ by interchanging $x_1$ and $x_2$; then $N_s$ and $N_s'$ are not isomorphic.

**Proposition.** Connectedness genuinely needs almost level-1 intermediates when $k=|X|-1$: for $|X|=2$, $k=1$, the two semi-directed level-1 networks that differ by swapping the leaves are not joined by any CET sequence within level-1 networks.

## Sources

- Simone Linz and Kristina Wicke, "Exploring spaces of semi-directed level-1 networks", Journal of Mathematical Biology 87 (2023), 70, <https://doi.org/10.1007/s00285-023-02004-5>; numbering as in arXiv:2301.10818: Section 5.1, the example motivating weak connectedness before Theorem 5.1.
