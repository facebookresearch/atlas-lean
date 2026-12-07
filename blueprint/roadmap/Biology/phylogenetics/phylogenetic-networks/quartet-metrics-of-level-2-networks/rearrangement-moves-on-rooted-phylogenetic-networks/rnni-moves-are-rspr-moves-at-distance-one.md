# rNNI moves are rSPR moves at distance one

This page compares two rearrangement moves on binary rooted phylogenetic networks: the rNNI move and the rSPR move that regrafts a pruned arc at distance one. It asks how the networks reachable from a network by one move of the first kind relate to those reachable by one move of the second kind.

**Networks.** A binary rooted phylogenetic network on a leaf set $X$ is a directed acyclic graph with one root (indegree $0$, outdegree $1$), leaves labelled bijectively by $X$ (indegree $1$, outdegree $0$), bifurcations (indegree $1$, outdegree $2$) and reticulations (indegree $2$, outdegree $1$).

**rNNI move.** Say $N$ has an arc on $\{u, v\}$ if it contains $uv$ or $vu$. If $N$ has distinct vertices $s, u, v, t$ with arcs on $\{s,u\}$, $\{u,v\}$, $\{v,t\}$ and none on $\{u,t\}$, $\{s,v\}$, an rNNI move replaces the arcs on $\{s,u\}, \{u,v\}, \{v,t\}$ by arcs on $\{u,t\}, \{u,v\}, \{s,v\}$ such that (1) the in- and outdegrees of $s$ and $t$ are unchanged, (2) the in- and outdegrees of $u$ and $v$ stay at most $2$, and (3) the result is acyclic. The arc on $\{u,v\}$ may be reversed.

**rSPR move.** Let $xz$, $zy$ and $x'y'$ be three arcs of a binary rooted network $N$ with $x' \ne z \ne y'$, such that none of $x'z$, $zy'$ and $xy$ is an arc of $N$. An rSPR move replaces the arcs $xz, zy, x'y'$ by $x'z, zy', xy$, provided the result is acyclic. The arcs $xz$ and $zy$ are the donor arcs and $x'y'$ is the recipient arc. The move prunes the arc joining $z$ to its third neighbour and regrafts its tail or head from the donor arcs onto the recipient arc.

**$\mathrm{rSPR}^1$ move.** An $\mathrm{rSPR}^1$ move is an rSPR move that prunes an arc and regrafts it at distance one: its recipient arc $x'y'$ has $x$ or $y$ as an endpoint, so it is incident to a donor arc.

**Theorem.** Let $N$ and $N'$ be binary rooted phylogenetic networks. Then $N$ can be turned into $N'$ by one rNNI move if and only if it can be turned into $N'$ by one $\mathrm{rSPR}^1$ move.

## Sources

- P. Gambette, L. van Iersel, M. Jones, M. Lafond, F. Pardi, C. Scornavacca, "Rearrangement moves on rooted phylogenetic networks", PLoS Computational Biology 13 (2017) e1005611, Results, Theorem 4, <https://doi.org/10.1371/journal.pcbi.1005611> (PMC5557604).
