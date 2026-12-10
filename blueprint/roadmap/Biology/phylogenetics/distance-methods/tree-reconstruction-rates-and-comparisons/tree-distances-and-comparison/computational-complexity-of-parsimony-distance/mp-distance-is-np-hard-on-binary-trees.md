# MP distance is NP-hard on binary trees

This page is about the complexity of computing the maximum parsimony distance exactly, with no bound on the number of character states, when both input phylogenetic trees are binary.

For phylogenetic trees $\mathcal T_1,\mathcal T_2$ on the same taxon set $X$ and a character $f:X\to C$ (a finite set of states), let $l_f(\mathcal T)$ be the parsimony score of $f$ on $\mathcal T$ (the minimum number of edges whose endpoints receive different states over all extensions of $f$ to the internal vertices, computable by Fitch's algorithm). A tree is **binary** when every vertex is a leaf or has degree 3 (a root, if present, has degree 2). The **maximum parsimony (MP) distance** is

$$d_{MP}(\mathcal T_1,\mathcal T_2)=\max_f\bigl|l_f(\mathcal T_1)-l_f(\mathcal T_2)\bigr|,$$

the maximum over all characters on $X$. $d_{MP}$ is a metric on unrooted tree shapes and does not depend on rooting, since parsimony scores do not.

**Theorem.** Computing $d_{MP}(\mathcal T_1,\mathcal T_2)$ is NP-hard even when both trees are binary.

Earlier hardness results needed multifurcating input trees. Binary trees are the main case in practice.

## Depends on

- [Fitch's algorithm computes the small-parsimony score](../../../../likelihood-and-parsimony/small-parsimony-problem/fitch-score-eq.md)

## Proof depends on

None.

## Expansion

The reduction builds, from a cubic graph $G=(V,E)$ (every vertex has degree $3$), a pair of binary trees $\mathcal T_E$ and $\mathcal T_V$ with leaves encoding edge–vertex incidences. It adds a **symmetry-breaking gadget** (a large rigid subtree pattern). This gadget forces every optimal character (one attaining the maximum) to satisfy $l_f(\mathcal T_E)<l_f(\mathcal T_V)$ and to have a prescribed structure, so optimal characters correspond to edge colourings of $G$. The reduction is from deciding whether the chromatic index $\chi'(G)$ of a cubic graph is $3$. Here $\chi'(G)$ is the minimum number of colours in a colouring of the edges where no two edges with a common endpoint share a colour, and this decision is Holyer's NP-complete problem. For a computable integer $P$, $d_{MP}(\mathcal T_E,\mathcal T_V)=P$ if $G$ is $3$-edge-colourable and at most $P-1$ otherwise. Several auxiliary gadget properties are verified computationally with the ILP.

## Sources

- Steven Kelk, Mareike Fischer, "On the complexity of computing MP distance between binary phylogenetic trees", arXiv (2014). Theorem 4.6 (Section 4). <https://doi.org/10.48550/arXiv.1412.4076>. Published version: Annals of Combinatorics 21(4) (2017), 573–604, <https://doi.org/10.1007/s00026-017-0361-1>; the locator above refers to the arXiv version.
