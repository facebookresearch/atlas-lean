# Convex reduction of two-state parsimony distance

This page asks which two-state characters attain the two-state maximum parsimony distance between two unrooted binary phylogenetic trees on the same taxa, and how convex characters on one of the two trees relate to them.

**Setting.** Let $T, T'$ be unrooted binary phylogenetic trees on a taxon set $X$ with $|X| = n \ge 4$. A *character* is a partition of $X$ into states; a *two-state* character has exactly two states, here called red and blue. An *extension* of $f$ to $T$ labels all vertices, and the parsimony score $l_f(T)$ is the minimum number of edges with differently labeled ends over all extensions; an extension attaining this minimum is *optimal*. The *two-state maximum parsimony distance* is

$$d^2_{MP}(T, T') = \max_{f \text{ two-state}} |l_f(T) - l_f(T')|.$$

A character is *convex* on $T$ if the minimal subtrees spanning its states are vertex-disjoint; it is *covering* if these subtrees together cover all vertices of $T$. The *natural covering extension* of a covering convex character labels every vertex of $T$ with the state whose minimal spanning subtree contains it. Polynomial time means time polynomial in $n$.

**Theorem.** Let $n \ge 4$. There is a covering convex character $f_c$ on one of the two trees, say $T$, such that each state of $f_c$ contains at least two taxa, and its states can be recolored red and blue in polynomial time to give a two-state character $f_2$ with
$$d^2_{MP}(T, T') = |l_{f_2}(T) - l_{f_2}(T')| = l_{f_2}(T') - l_{f_2}(T).$$
Moreover $f_c$ has a unique optimal extension to $T$, its natural covering extension.

## Expansion

In an optimal two-state extension, cutting the mutation edges leaves a forest whose components can be taken to contain at least two taxa each; reading the components as states gives a convex character that pays exactly one mutation per cut edge on $T$, while on $T'$ the red/blue recoloring can only cost more, so the maximum is attained by such characters.

## Sources

- Steven Kelk, Ruben Meuwese and Stephan Wagner, "Convex Characters, Algorithms, and Matchings", SIAM Journal on Discrete Mathematics 38 (2024), 380–411, <https://doi.org/10.1137/21m1463999>; numbering as in arXiv:2111.12632: Theorem 4 and Corollary 2.
