# Two-state MP distance is NP-hard and APX-hard

This page is about the complexity of computing, exactly or approximately, the maximum parsimony distance restricted to two-state characters, as used for morphological data, when both input trees are binary.

For phylogenetic trees $\mathcal T_1,\mathcal T_2$ on the same taxon set $X$ and a character $f:X\to C$ (a finite set of states), let $l_f(\mathcal T)$ be the parsimony score of $f$ on $\mathcal T$ (the minimum number of edges whose endpoints receive different states over all extensions of $f$ to the internal vertices, computable by Fitch's algorithm). A tree is **binary** when every vertex is a leaf or has degree 3 (a root, if present, has degree 2). The **maximum parsimony (MP) distance** is

$$d_{MP}(\mathcal T_1,\mathcal T_2)=\max_f\bigl|l_f(\mathcal T_1)-l_f(\mathcal T_2)\bigr|,$$

the maximum over all characters on $X$. The two-state distance $d^{\,2}_{MP}$ is the same maximum restricted to characters with at most $2$ states. An algorithm approximates $d^{\,2}_{MP}$ within a factor $1-\varepsilon$ when it always returns a value between $(1-\varepsilon)\,d^{\,2}_{MP}$ and $d^{\,2}_{MP}$. $\mathrm P$ and $\mathrm{NP}$ are the classes of decision problems that can be solved, respectively verified, in polynomial time.

**Theorem.** Computing the two-state distance $d^{\,2}_{MP}$ is NP-hard on binary trees, and in fact APX-hard: there is $\varepsilon>0$ such that no polynomial-time algorithm approximates $d^{\,2}_{MP}$ within a factor $1-\varepsilon$ unless $\mathrm P=\mathrm{NP}$.

## Depends on

- [Fitch's algorithm computes the small-parsimony score](../../../../likelihood-and-parsimony/small-parsimony-problem/fitch-score-eq.md)

## Proof depends on

None.

## Expansion

The reduction builds, from a cubic graph $G=(V,E)$ (every vertex has degree $3$), a pair of binary trees $\mathcal T_E$ and $\mathcal T_V$ with leaves encoding edge–vertex incidences. It adds a two-state **symmetry-breaking gadget** (a large rigid subtree pattern). This gadget forces every optimal character (one attaining the maximum) to satisfy $l_f(\mathcal T_V)<l_f(\mathcal T_E)$ and to have a prescribed structure. The reduction is from CUBIC MAX CUT. A two-state character on $\mathcal T_V$ encodes a bipartition $V_1\cup V_2$, and the score difference counts cut edges up to an affine transformation. CUBIC MAX CUT is APX-hard, and the transformation preserves approximation ratios up to a constant, so $d^{\,2}_{MP}$ is APX-hard. Several auxiliary gadget properties are verified computationally with the ILP.

## Sources

- Steven Kelk, Mareike Fischer, "On the complexity of computing MP distance between binary phylogenetic trees", arXiv (2014). Theorem 5.6 and Corollary 5.7 (Section 5). <https://doi.org/10.48550/arXiv.1412.4076>. Published version: Annals of Combinatorics 21(4) (2017), 573–604, <https://doi.org/10.1007/s00026-017-0361-1>; the locators above refer to the arXiv version.
