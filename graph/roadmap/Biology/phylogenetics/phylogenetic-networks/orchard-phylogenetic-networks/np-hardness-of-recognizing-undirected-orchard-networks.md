# NP-hardness of recognizing undirected orchard networks

**Definitions.** Rooted binary orchard networks (defined via cherry and reticulated-cherry reductions) are as in [Orchard networks and cherry picking](orchard-networks-and-cherry-picking.md). An *undirected binary phylogenetic network* on $X$ is a simple connected graph whose vertices of degree at most $1$ are its *leaves*, labelled bijectively by $X$, and whose other vertices have degree $3$; the single vertex labelled by the one element of $X$ is such a network. In an undirected binary phylogenetic network, an ordered pair of leaves $(x,y)$ is *reducible* if (i) $x$ and $y$ have a common neighbour (*cherry*; reducing deletes $x$), (ii) the neighbours of $x$ and $y$ are joined by an edge that is not a cut edge (*2-chain*; reducing deletes that edge), or (iii) $\{x,y\}$ is the network's only edge (reducing deletes $x$); degree-$2$ vertices are then suppressed. An undirected binary network is an *orchard* if some sequence of such reductions reduces it to a single vertex. Orchards model tree-like evolution with horizontal gene transfer. An *orientation* of an undirected network with at least one edge subdivides one edge with a new vertex $v$, adds a root $\rho$ and the arc $(\rho,v)$, and directs all edges; the orientation of the edgeless network with single vertex $v$ adds a root $\rho$ and the arc $(\rho,v)$; an *orchard orientation* is an orientation that is a rooted orchard.

**Theorem.**

1. An undirected binary network is an orchard if and only if it has an orchard orientation.
2. **Orchard Recognition** (is a given undirected binary network an orchard?) and **Orchard Orientation** (does it have an orchard orientation?) are NP-hard.

By contrast, recognizing whether a *directed* network is an orchard takes polynomial time, since cherries and reticulated cherries can be reduced greedily in any order.

## Depends on

- [Orchard networks and cherry picking](orchard-networks-and-cherry-picking.md)

## Expansion

The equivalence (1) shows that undirected reduction sequences correspond to rooted ones for a suitable root placement, but fixing the root does not make the problem easy: the reduction below forces the root into a fixed subnetwork and the problem stays NP-hard. The source attributes the difficulty to the instability of reducible pairs: unlike in the rooted case, reducing one pair can destroy others, so the choice of which pair to reduce has non-local effects. Hardness is by reduction from 3-SAT: a fixed subnetwork (the "sheep") can only be oriented as an orchard if the root lies inside it, so any successful reduction sequence must chase through the network and end in the sheep. Choice widgets encode truth assignments, wire, and-, replicator and clause widgets propagate them, and a formula is satisfiable if and only if the assembled network is an orchard. A rooted orchard is equivalently a network admitting a horizontal-gene-transfer-consistent labelling, i.e. it can be drawn as a base tree with horizontal arcs.

## Sources

- Jordan Dempsey, Leo van Iersel, Mark Jones, Yukihiro Murakami and Norbert Zeh, "A wild sheep chase through an orchard", Journal of Computer and System Sciences 165 (2027), 103879, <https://doi.org/10.1016/j.jcss.2026.103879>; numbering as in arXiv:2408.10769: Section 2 (reductions, orientations, Theorem 2.1), Theorem 3.1 and Section 4 (widgets, Theorem 4.18).
