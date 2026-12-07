# rNNI moves that preserve tree-basedness

This page asks when a rooted nearest neighbour interchange that exchanges two neighbouring vertices along a path of a support tree of a tree-based phylogenetic network is a valid move, and when the network that it produces is again tree-based.

**Definitions.** A (binary) **rooted phylogenetic network** on a leaf set $X$ is a simple directed acyclic graph with a single root (in-degree $0$, out-degree $1$ or $2$), leaves (in-degree $1$, out-degree $0$) labelled bijectively by $X$, tree vertices (in-degree $1$, out-degree $2$) and reticulations (in-degree $2$, out-degree $1$). It is **tree-based** if it has a spanning tree $T$ (a *support tree*) whose leaves are exactly the leaves of the network. For an arc $(x,y)$, the vertex $x$ is its *source* and $y$ is its *target*, and the arc *points away from* $x$ and *towards* $y$. For two vertices $x, y$, the symbol $xy$ denotes an arc of the network on $\{x,y\}$, in either direction.

A **rooted nearest neighbour interchange** (rNNI) move on arcs on $\{a,b\}, \{b,c\}, \{c,d\}$ replaces them by arcs on $\{a,c\}, \{b,c\}, \{b,d\}$. The move must keep the in- and out-degrees of $a$ and $d$, keep those of $b$ and $c$ in $\{1, 2\}$, and leave an acyclic phylogenetic network. For a path $u \to v \to w \to z$ with arcs $e$ at $v$ and $f$ at $w$, the rNNI move swapping the attachment points of $e$ and $f$ replaces the path by $u \to w \to v \to z$, while $e$ stays incident to $v$ and $f$ stays incident to $w$. So it relocates $w$ onto the arc $uv$.

**Lemma.** Let $N$ be tree-based with support tree $T$, let $u \to v \to w \to z$ be a path in $T$, and let $e, f$ be arcs of $N$ off this path incident to $v$ and $w$. The rNNI move swapping the attachment points of $e$ and $f$ is valid and yields a tree-based network if any of the following holds:

- $f$ points away from $w$ and $e \ne vz$;
- $e$ points towards $v$ and $f \ne uw$;
- $f \ne uw$, $e \ne vz$, and $N$ has no directed path from the target of $e$ to the source of $f$.

## Expansion

The proof of rNNI connectivity of tree-based networks routes every network to a canonical form. Starting from any tree-based network with a fixed support tree, the lemma supplies moves that push reticulation arcs step by step towards the root while preserving a support tree, until the burl-rooted form is reached.

## Sources

- Péter L. Erdős, Andrew Francis and Tamás Róbert Mezei, "Rooted NNI moves on tree-based phylogenetic networks", arXiv (2020), Section 3 (Lemma 3.1), <https://doi.org/10.48550/arXiv.2003.07283>.
- P. Gambette, L. van Iersel, M. Jones, M. Lafond, F. Pardi and C. Scornavacca, "Rearrangement moves on rooted phylogenetic networks", PLoS Computational Biology 13 (2017), e1005611, definition of rNNI moves, <https://doi.org/10.1371/journal.pcbi.1005611>.
