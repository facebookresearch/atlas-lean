# Bounded-state MP distance is NP-hard for i ≥ 4

This page is about the complexity of computing the maximum parsimony distance when characters may use at most a fixed number $i$ of states, as with DNA or protein alphabets, and both input trees are binary.

For phylogenetic trees $\mathcal T_1,\mathcal T_2$ on the same taxon set $X$ and a character $f:X\to C$ (a finite set of states), let $l_f(\mathcal T)$ be the parsimony score of $f$ on $\mathcal T$ (the minimum number of edges whose endpoints receive different states over all extensions of $f$ to the internal vertices, computable by Fitch's algorithm). A tree is **binary** when every vertex is a leaf or has degree 3 (a root, if present, has degree 2). The **maximum parsimony (MP) distance** is

$$d_{MP}(\mathcal T_1,\mathcal T_2)=\max_f\bigl|l_f(\mathcal T_1)-l_f(\mathcal T_2)\bigr|,$$

the maximum over all characters on $X$. $d^{\,i}_{MP}$ denotes the same maximum restricted to characters with at most $i$ states.

**Theorem.** For every fixed $i\ge4$, computing $d^{\,i}_{MP}$ on binary trees is NP-hard.

## Depends on

- [Fitch's algorithm computes the small-parsimony score](../../../../likelihood-and-parsimony/small-parsimony-problem/fitch-score-eq.md)

## Proof depends on

- [MP distance is NP-hard on binary trees](mp-distance-is-np-hard-on-binary-trees.md)

## Expansion

In the reduction from the chromatic index of a cubic graph that proves the unbounded case, optimal characters use a bounded number of states. A character that reaches the threshold value $P$ needs only $4$ states: the $3$ colours of a proper edge colouring of the graph, plus one colour for the symmetry-breaking gadget. This gives the fixed-$i$ corollary.

## Sources

- Steven Kelk, Mareike Fischer, "On the complexity of computing MP distance between binary phylogenetic trees", arXiv (2014). Corollary 4.7 (Section 4). <https://doi.org/10.48550/arXiv.1412.4076>. Published version: Annals of Combinatorics 21(4) (2017), 573–604, <https://doi.org/10.1007/s00026-017-0361-1>; the locator above refers to the arXiv version.
