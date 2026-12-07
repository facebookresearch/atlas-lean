# Improved bounded states theorem for MP distance

This page asks how many states a character needs in order to attain the maximum parsimony distance between two unrooted binary phylogenetic trees, when the character must be convex on one of the two trees. It gives an upper bound on that number in terms of the distance itself.

**Setting.** For unrooted binary phylogenetic trees $T_1, T_2$ on a taxon set $X$ (trees whose inner nodes have degree 3 and whose leaves are bijectively labelled by $X$) and a character $\chi : X \to C$ (a surjective map onto a set $C$ of states, so $\chi$ has $|\chi(X)|$ states), let $\ell(T, \chi)$ be the parsimony score (minimum number of state changes on $T$ over extensions of $\chi$, that is, maps from the nodes of $T$ to $C$ that agree with $\chi$ on $X$). The *maximum parsimony distance* is

$$d_{\mathrm{MP}}(T_1, T_2) = \max_\chi \bigl|\ell(T_1, \chi) - \ell(T_2, \chi)\bigr| .$$

A character is *convex* on $T$ if $\ell(T, \chi) = |\chi(X)| - 1$, i.e. each state class induces a connected subtree. A character $\chi$ is *optimal* for $(T_1, T_2)$ if $\bigl|\ell(T_1, \chi) - \ell(T_2, \chi)\bigr| = d_{\mathrm{MP}}(T_1, T_2)$. The maximum is always attained by a character convex on one of the trees (an *optimal convex character*).

**Theorem.** Every pair with $d_{\mathrm{MP}}(T_1, T_2) \ge 1$ admits an optimal convex character with at most $2\, d_{\mathrm{MP}}(T_1, T_2)$ states, improving the earlier bound $7\, d_{\mathrm{MP}}(T_1, T_2) - 5$.

## Depends on

- [Fitch's algorithm](../../likelihood-and-parsimony/small-parsimony-problem/fitch.md)

## Proof depends on

None.

## Expansion

Among optimal convex characters take one with the fewest states. A *good pair* of states could be merged without lowering the score difference, so a minimal character has none; this forbids many adjacencies between singleton-like states in the quotient structure. An adjacency theorem then bounds the number of state components that can sit on the macro-edges of the tree spanned by the remaining structure, by counting edges in trees with $m$ leaves (at most $2m-3$), and induction yields the bound $2k$ for $k = d_{\mathrm{MP}}(T_1, T_2)$. Since convex characters on $s$ states number only polynomially many for fixed $s$, the bound shrinks the search space for computing $d_{\mathrm{MP}}$.

## Sources

- M. Fischer, S. Kelk, S. Vazquez Alferez, "A strengthened bound on the number of states required to characterize maximum parsimony distance", *Theoretical Computer Science* 1080 (2026), 116057, Improved Bounded States Theorem (Sections 2 and 4), <https://doi.org/10.1016/j.tcs.2026.116057> (preprint arXiv:2506.09888).
