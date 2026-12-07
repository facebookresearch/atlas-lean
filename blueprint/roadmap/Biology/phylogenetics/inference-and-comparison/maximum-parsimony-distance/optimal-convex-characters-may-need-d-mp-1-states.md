# Optimal convex characters may need d_MP + 1 states

This page asks whether the number of states that a convex character needs to attain the maximum parsimony distance can always be as small as the distance itself. It answers this with an explicit family of tree pairs.

**Setting.** For unrooted binary phylogenetic trees $T_1, T_2$ on a taxon set $X$ (trees whose inner nodes have degree 3 and whose leaves, here $n = |X|$ of them, are bijectively labelled by $X$) and a character $\chi : X \to C$ (a surjective map onto a set $C$ of states, so $\chi$ has $|\chi(X)|$ states), let $\ell(T, \chi)$ be the parsimony score (minimum number of state changes on $T$ over extensions of $\chi$, that is, maps from the nodes of $T$ to $C$ that agree with $\chi$ on $X$). The *difference* given by $\chi$ is $\bigl|\ell(T_1, \chi) - \ell(T_2, \chi)\bigr|$, and the *maximum parsimony distance* is

$$d_{\mathrm{MP}}(T_1, T_2) = \max_\chi \bigl|\ell(T_1, \chi) - \ell(T_2, \chi)\bigr| .$$

A character *attains the distance* if its difference equals $d_{\mathrm{MP}}(T_1, T_2)$. A character is *convex* on $T$ if $\ell(T, \chi) = |\chi(X)| - 1$, i.e. each state class induces a connected subtree. The maximum is always attained by a character convex on one of the trees (an *optimal convex character*).

**Proposition.** For every $r \ge 1$ there are binary trees $T_1, T_2$ on $n = 4r$ leaves with $d_{\mathrm{MP}}(T_1, T_2) = r$ such that some character convex on $T_1$ or $T_2$ with exactly $r + 1$ states attains the distance, while every character with at most $r$ states that is convex on $T_1$ or on $T_2$ gives a difference $< r$. Hence an optimal *convex* character sometimes needs $d_{\mathrm{MP}} + 1$ states.

## Depends on

- [Fitch's algorithm](../../likelihood-and-parsimony/small-parsimony-problem/fitch.md)

## Proof depends on

None.

## Expansion

Empirically far fewer than $k+1$ states, where $k = d_{\mathrm{MP}}(T_1, T_2)$, usually suffice.

## Sources

- M. Fischer, S. Kelk, S. Vazquez Alferez, "A strengthened bound on the number of states required to characterize maximum parsimony distance", *Theoretical Computer Science* 1080 (2026), 116057, Proposition 1 (section "A lower bound on the number of states"), <https://doi.org/10.1016/j.tcs.2026.116057> (preprint arXiv:2506.09888).
