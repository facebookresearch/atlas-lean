# Undirected orchards via orchard orientations

This page compares two notions of an undirected orchard. The first is reducibility by undirected cherry and 2-chain reductions. The second is the existence of a root placement and edge directions that turn the network into a rooted orchard. The page answers whether these two notions agree.

**Definitions.** Rooted binary orchard networks (defined via cherry and reticulated-cherry reductions) are as in [Orchard networks and cherry picking](orchard-networks-and-cherry-picking.md). A rooted network is an orchard if some sequence of cherry and reticulated-cherry reductions reduces it to a single arc from its root to its only leaf. An *undirected binary phylogenetic network* on a finite set of taxa $X$ is a simple connected graph whose vertices of degree at most $1$ are its *leaves*, labelled bijectively by $X$, and whose other vertices have degree $3$; the single vertex labelled by the one element of $X$ is such a network. A *cut edge* is an edge whose removal disconnects the network. To *suppress* a degree-$2$ vertex is to remove it and join its two neighbours by an edge. In an undirected binary phylogenetic network, an ordered pair of leaves $(x,y)$ is *reducible* if (i) $x$ and $y$ have a common neighbour (*cherry*; reducing deletes $x$), (ii) the neighbours of $x$ and $y$ are joined by an edge that is not a cut edge (*2-chain*; reducing deletes that edge), or (iii) $\{x,y\}$ is the network's only edge (reducing deletes $x$); degree-$2$ vertices are then suppressed. An undirected binary network is an *orchard* if some sequence of such reductions reduces it to a single vertex. Orchards model tree-like evolution with horizontal gene transfer. An *orientation* of an undirected network with at least one edge subdivides one edge with a new vertex $v$, adds a root $\rho$ and the arc $(\rho,v)$, and directs all edges; the orientation of the edgeless network with single vertex $v$ adds a root $\rho$ and the arc $(\rho,v)$; an *orchard orientation* is an orientation that is a rooted orchard.

**Theorem.** An undirected binary network is an orchard if and only if it has an orchard orientation.

## Depends on

- [Orchard networks and cherry picking](orchard-networks-and-cherry-picking.md)

## Proof depends on

- [Orchard networks and cherry picking](orchard-networks-and-cherry-picking.md)

## Expansion

The equivalence shows that undirected reduction sequences correspond to rooted ones for a suitable root placement.

## Sources

- Jordan Dempsey, Leo van Iersel, Mark Jones, Yukihiro Murakami and Norbert Zeh, "A wild sheep chase through an orchard", Journal of Computer and System Sciences 165 (2027), 103879, <https://doi.org/10.1016/j.jcss.2026.103879>; numbering as in arXiv:2408.10769: Section 2, Theorem 2.1.
