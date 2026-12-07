# Tail-move connectivity of tree-based networks

This page asks whether distance-1 tail moves, which relocate the source of one arc to a nearby arc, can turn any rooted tree-based phylogenetic network into any other one with the same leaf set, the same number of reticulations and the same root out-degree.

**Definitions.** A (binary) **rooted phylogenetic network** on a leaf set $X$ is a simple directed acyclic graph with a single root (in-degree $0$, out-degree $1$ or $2$), leaves (in-degree $1$, out-degree $0$) labelled bijectively by $X$, tree vertices (in-degree $1$, out-degree $2$) and reticulations (in-degree $2$, out-degree $1$). Two networks are the same if a graph isomorphism maps one to the other and keeps the leaf labels. A network is **tree-based** if it has a spanning tree $T$ (a *support tree*) whose leaves are exactly the leaves of the network. The number of reticulations $k$ is the network's *tier*, and the out-degree $d$ of the root is its *root out-degree*.

A **tail move** of an arc $e = (u,v)$ to an arc $f$ deletes $e$, subdivides $f$ with a new vertex $u'$, suppresses $u$ and adds $(u', v)$. The move is allowed only if the result is again a phylogenetic network, and it is a *distance-$d$* tail move if, after deleting $e$ and subdividing $f$ with $u'$, a shortest path from $u$ to $u'$ in the underlying undirected graph has $d+1$ arcs.

**Theorem.** Fix a leaf set $X$ and $k \ge 0$, except the single case $|X|=2$ and $k=1$, and consider the space of rooted tree-based networks on $X$ with $k$ reticulations and root out-degree $2$. The same space is connected under distance-$1$ tail moves.

The source states this theorem for all leaf sets and tiers, but the case $|X|=2$ and $k=1$ must be left out. In that case every network in the space has a root $r$, a tree vertex $t$, a reticulation $h$ and arcs $r \to t$, $r \to h$, $t \to h$, with one leaf below $t$ and the other leaf below $h$. There are two such networks, one for each placement of the two labels. Every valid tail move on either network gives the same network again, so the two networks are not connected. The second source also excludes this two-leaf, one-reticulation network from its tail-move results.

The root out-degree $d$ cannot be left free. Let $E$ be the arc set of the network. Counting in- and out-degrees gives $|X|+k-d$ tree vertices and $|E|=2|X|+3k-d$ arcs, and tail moves keep the vertex set and $|E|$, so they never change $d$. For example, for $|X|=2$ and $k=0$ the cherry (a root with two leaf children, $d=2$) and the planted cherry (a root whose single child is a tree vertex with two leaf children, $d=1$) are not connected.

## Expansion

The proof follows the proof of [rNNI connectivity of tree-based networks](rnni-connectivity-of-tree-based-networks.md), which routes every network through rNNI moves to a burl-rooted tree, a canonical form with all reticulations next to the root. Each such rNNI is either already a distance-1 tail move or can be simulated by two of them, which gives the tail-move theorem.

## Sources

- Péter L. Erdős, Andrew Francis and Tamás Róbert Mezei, "Rooted NNI moves on tree-based phylogenetic networks", arXiv (2020), Section 4.1 (Theorem 4.3), <https://doi.org/10.48550/arXiv.2003.07283>.
- R. Janssen, M. Jones, P. L. Erdős, L. van Iersel and C. Scornavacca, "Exploring the tiers of rooted phylogenetic network space using tail moves", Bulletin of Mathematical Biology 80 (2018), 2177–2208, Definition 2.6 (tail moves and their distance), <https://doi.org/10.48550/arXiv.1708.07656>.
