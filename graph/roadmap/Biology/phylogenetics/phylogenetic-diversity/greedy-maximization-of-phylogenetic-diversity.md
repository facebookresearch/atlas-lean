# Greedy maximization of phylogenetic diversity

This node covers the following result. Let $T$ be an unrooted phylogenetic $X$-tree with nonnegative edge weights $\lambda$, and for $W \subseteq X$ let $PD(W)$ be the total weight of the minimal subtree of $T$ connecting $W$. For $k \ge 2$, the $k$-element subsets of $X$ of maximum $PD$ are exactly those obtained by choosing a pair of leaves at maximum distance in $(T, \lambda)$ and then repeatedly adding a leaf that maximizes the increase in $PD$.

## Depends on

- [Taxa on one side of a tree edge](../distance-methods/neighbor-joining/side.md)
- [Sum over a finite set](../../../Algebra/big-operators/sums-and-products-over-finite-sets/sum.md)

## Proof depends on

- [Two sides of a tree edge partition the taxa](../distance-methods/neighbor-joining/side-swap.md)
- [Splits of two tree edges are compatible](../distance-methods/neighbor-joining/side-compat.md)
- [Split-based phylogenetic diversity game](split-pdgame.md)
- [A weight-independent exchange for compatible split diversity](../splits-and-quartets/tree-spaces-and-split-systems/exchange-for-compatible-split-diversity.md)
- [A function on a nonempty finite set attains its maximum](../../../SetTheory/finite-sets/bounds-and-extrema-of-finite-sets/exists-max-image.md)

## Expansion

- The minimal subtree connecting a leaf set, its edge splits and its total weight.
- Diameter pairs, maximum-gain additions and the family of greedy sets at each size.
- Optimality of every greedy set and reachability of every maximum-diversity set, including ties.

## Sources

- [Taxa on one side of a tree edge](../distance-methods/neighbor-joining/side.md) and [Split-based phylogenetic diversity game](split-pdgame.md), for the edge-side and scoring conventions. The proof of the inherited greedy characterization, in both directions, is derived here.
- Original attribution: M. Steel, *Phylogenetic diversity and the greedy algorithm*, Syst. Biol. 54 (2005), 527–529, DOI:10.1080/10635150590947023 (not read; unverified).
