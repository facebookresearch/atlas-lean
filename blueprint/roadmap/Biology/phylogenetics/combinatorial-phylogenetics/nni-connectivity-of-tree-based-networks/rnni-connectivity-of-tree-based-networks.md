# rNNI connectivity of tree-based networks

This page asks whether rooted nearest neighbour interchange moves can turn any rooted tree-based phylogenetic network into any other one with the same leaf set, the same number of reticulations and the same root out-degree, while staying among tree-based networks.

**Definitions.** A (binary) **rooted phylogenetic network** on a leaf set $X$ is a simple directed acyclic graph with a single root (in-degree $0$, out-degree $1$ or $2$), leaves (in-degree $1$, out-degree $0$) labelled bijectively by $X$, tree vertices (in-degree $1$, out-degree $2$) and reticulations (in-degree $2$, out-degree $1$). It is **tree-based** if it has a spanning tree $T$ (a *support tree*) whose leaves are exactly the leaves of the network; equivalently, it is a rooted $X$-tree with extra arcs joining subdivision points of its edges. The number of reticulations $k$ is the network's *tier*, and the out-degree $d$ of the root is its *root out-degree*.

A **rooted nearest neighbour interchange** (rNNI) move on arcs on $\{a,b\}, \{b,c\}, \{c,d\}$ replaces them by arcs on $\{a,c\}, \{b,c\}, \{b,d\}$. The move must keep the in- and out-degrees of $a$ and $d$, keep those of $b$ and $c$ in $\{1, 2\}$, and leave an acyclic phylogenetic network; it does not change the tier.

**Theorem.** For every leaf set $X$ and every $k \ge 0$, the space of rooted tree-based networks on $X$ with $k$ reticulations and root out-degree $2$ is connected under rNNI moves: any two such networks are joined by a sequence of rNNI moves through tree-based networks.

The root out-degree $d$ cannot be left free. Let $E$ be the arc set of the network. Counting in- and out-degrees gives $|X|+k-d$ tree vertices and $|E|=2|X|+3k-d$ arcs, and rNNI moves keep the vertex set and $|E|$, so they never change $d$. For example, for $|X|=2$ and $k=0$ the cherry (a root with two leaf children, $d=2$) and the planted cherry (a root whose single child is a tree vertex with two leaf children, $d=1$) are not connected.

## Expansion

The proof routes every network to a canonical form. A **burl-rooted tree** of tier $k$ has a path $\rho, b_1, \dots, b_k, \ell_1$ from the root $\rho$ through all $k$ reticulations $b_1, \dots, b_k$ to one leaf $\ell_1$, while every other root-to-leaf path starts $\rho, a_1, \dots, a_k$ through tree vertices, with arcs $(a_i, b_i)$. All reticulations thus sit in a ladder-like "burl" next to the root, and below it hangs an ordinary rooted tree on $X \setminus \{\ell_1\}$. Burl-rooted trees of a fixed tier are connected under rNNI, because rNNI moves restricted to the tree part are classical rooted NNI moves, which connect rooted tree space, and leaves can be exchanged into the burl. Starting from any tree-based network with a fixed support tree, the lemma on rNNI moves that preserve tree-basedness supplies moves that push reticulation arcs step by step towards the root while preserving a support tree, until the burl-rooted form is reached. Connectivity guarantees that local search over tree-based networks, for example in MCMC or heuristic network inference, can in principle reach every network of the tier.

## Sources

- Péter L. Erdős, Andrew Francis and Tamás Róbert Mezei, "Rooted NNI moves on tree-based phylogenetic networks", arXiv (2020), Section 4 (Theorem 4.2), <https://doi.org/10.48550/arXiv.2003.07283>.
- P. Gambette, L. van Iersel, M. Jones, M. Lafond, F. Pardi and C. Scornavacca, "Rearrangement moves on rooted phylogenetic networks", PLoS Computational Biology 13 (2017), e1005611, definition of rNNI moves, <https://doi.org/10.1371/journal.pcbi.1005611>.
