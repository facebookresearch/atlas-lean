# Legal matchings suffice for two-state parsimony

This page asks which matchings of the core trees of two unrooted binary phylogenetic trees must be searched when the two-state maximum parsimony distance between the trees is computed through covering convex characters.

**Setting.** Let $T, T'$ be unrooted binary phylogenetic trees on a taxon set $X$ with $|X| = n \ge 4$. A *character* is a partition of $X$ into states; a *two-state* character has exactly two states, here called red and blue. An *extension* of $f$ to $T$ labels all vertices, and the parsimony score $l_f(T)$ is the minimum number of edges with differently labeled ends over all extensions. The *two-state maximum parsimony distance* is

$$d^2_{MP}(T, T') = \max_{f \text{ two-state}} |l_f(T) - l_f(T')|.$$

A character is *convex* on a tree $S \in \{T, T'\}$ if the minimal subtrees of $S$ spanning its states are vertex-disjoint; it is *covering* if these subtrees together cover all vertices of $S$. The *core tree* $S_c$ is $S$ with all leaves removed. A *matching* in $S_c$ is a set of edges of $S_c$ no two of which share an endpoint; for a matching $M$, $S_c - M$ is the forest left after deleting the edges of $M$, and $M$ is *legal* if $S_c - M$ has no component consisting of a single edge joined to two edges of $M$. The matching $M$ *induces* the character $f_M$ in which each component of $S_c - M$ contributes the taxa adjacent in $S$ to its nodes; by [Core-tree matchings encode convex characters](core-tree-matchings-encode-convex-characters.md), $f_M$ is a covering convex character on $S$ with at least two taxa per state. Joining two states of $f_M$ whenever an edge of $M$ connects their spanning subtrees gives a tree on the states; coloring the two sides of its bipartition red and blue gives the two-state character called the *red/blue recoloring* of $f_M$.

**Lemma.** To compute $d^2_{MP}(T, T')$, it suffices to consider legal matchings: there are a tree $T^* \in \{T, T'\}$ and a legal matching $M$ of its core tree $T^*_c$ such that the red/blue recoloring $f_2$ of the character $f_M$ induced by $M$ satisfies $d^2_{MP}(T, T') = |l_{f_2}(T) - l_{f_2}(T')|$.

## Sources

- Steven Kelk, Ruben Meuwese and Stephan Wagner, "Convex Characters, Algorithms, and Matchings", SIAM Journal on Discrete Mathematics 38 (2024), 380–411, <https://doi.org/10.1137/21m1463999>; numbering as in arXiv:2111.12632: Section 5, the observation on illegal islands preceding Definition 4.
