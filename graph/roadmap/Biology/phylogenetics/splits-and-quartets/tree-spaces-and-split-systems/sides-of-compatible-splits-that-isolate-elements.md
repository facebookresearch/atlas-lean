# Sides of compatible splits that isolate different elements are disjoint

Let $X$ be a finite set, $\mathcal S$ a set of pairwise [compatible](../splits-compatibility-ultrametrics-and-upgma/compatible.md) splits of $X$, and $B\subseteq X$ with $|B|\ge3$. For $b\in B$ let $V_b$ be the union of $\{b\}$ and of all sides $S$ of splits in $\mathcal S$ with $S\cap B=\{b\}$.

1. The sets $V_b$, $b\in B$, are pairwise disjoint.
2. If $A\subseteq X$ and $|A|<|B|$, then $V_b\cap A=\varnothing$ for some $b\in B$. In particular $b\notin A$.

The condition $|B|\ge3$ cannot be left out: both items can fail when $|B|=2$.

## Depends on

- [Split system](../../phylogenetic-diversity/is-split-system.md)
- [Compatible splits](../splits-compatibility-ultrametrics-and-upgma/compatible.md)

## Proof depends on

- [A map to a smaller finite set has a collision](../../../../Combinatorics/elementary-enumeration/pigeonhole-principle/a-map-to-a-smaller-finite-set-has-a-collision.md), for item 2

## Expansion

Compare item 1 with the clusters below the leaves of the subtree that a set of leaves spans in a tree.

## Sources

- C. Semple and M. Steel, *Phylogenetics*, Oxford University Press, 2003: background, for compatible splits.

The statement and its proof are derived here.
