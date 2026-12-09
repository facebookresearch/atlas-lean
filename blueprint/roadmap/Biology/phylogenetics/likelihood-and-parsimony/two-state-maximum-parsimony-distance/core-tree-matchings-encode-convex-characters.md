# Core-tree matchings encode convex characters

This page relates the covering convex characters of an unrooted binary phylogenetic tree that have at least two taxa in each state to the matchings of the tree left after deleting its leaves.

**Setting.** Let $T$ be an unrooted binary phylogenetic tree on a taxon set $X$ with $|X| = n \ge 3$. A *character* is a partition of $X$ into states. An *extension* of a character to $T$ labels all vertices of $T$, agreeing with the character on $X$; its *mutation edges* are the edges of $T$ with differently labeled ends. A character is *convex* on $T$ if the minimal subtrees spanning its states are vertex-disjoint; it is *covering* if these subtrees together cover all vertices of $T$. The *natural covering extension* of a covering convex character labels every vertex of $T$ with the state whose minimal spanning subtree contains it. The *core tree* $T_c$ is $T$ with all leaves removed. A *matching* in $T_c$ is a set of edges of $T_c$ no two of which share an endpoint, and $T_c - M$ is the forest left after deleting the edges of a matching $M$.

**Lemma.** Covering convex characters of $T$ with at least two taxa per state are in bijection with matchings of $T_c$. The bijection sends such a character to the set of mutation edges of its natural covering extension, and sends a matching $M$ to the partition of $X$ in which each component of $T_c - M$ contributes the taxa adjacent in $T$ to its nodes.

## Expansion

A covering convex character is determined by which internal edges it cuts, and those cut edges form a matching in the core tree because every internal vertex must keep two neighbors in its own block.

## Sources

- Steven Kelk, Ruben Meuwese and Stephan Wagner, "Convex Characters, Algorithms, and Matchings", SIAM Journal on Discrete Mathematics 38 (2024), 380–411, <https://doi.org/10.1137/21m1463999>; numbering as in arXiv:2111.12632: Lemma 6.
