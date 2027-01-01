# Weighted quartet score of a species tree

How well does a candidate species tree agree with a collection of unrooted gene trees when each gene-tree quartet counts according to its branch support, its branch lengths, or both? This page defines the weighted quartet score that weighted ASTRAL maximizes, together with its four per-quartet weights.

**Setting.** Let $\mathcal G$ be a set of $k$ unrooted gene trees on subsets of a taxon set of size $n$. For a gene tree $G$ and four of its leaves, $G{\restriction}Q$ is the induced quartet topology and $\delta_G(ab|cd) \in \{0, 1\}$ indicates that it is $ab|cd$ ($\delta_G(ab|cd) = 0$ also when $a, b, c, d$ are not all leaves of $G$). The *anchors* of $ab|cd$ in $G$ are the two internal nodes where the paths among $a, b, c$ and among $b, c, d$ meet. $P_G(\{a,b,c,d\})$ is the set of branches on the path between the anchors, $l_G(a, b)$ is the path length (in substitutions per site) from $a$ to $b$, and $s_G(e) \in [0,1]$ is the support of branch $e$. For a tree $S$ on the taxa, $\mathcal Q(S)$ is the set of all sets of four of its leaves, and $S{\restriction}Q$ is the quartet topology that $S$ induces on $Q \in \mathcal Q(S)$.

**Definition.** For a candidate species tree $S$ with quartet set $\mathcal Q(S)$,

$$W(S, \mathcal G) = \sum_{G \in \mathcal G} \sum_{Q \in \mathcal Q(S)} w_G(S{\restriction}Q),$$

with one of the per-quartet weights: unweighted, $w_G(ab|cd) = \delta_G(ab|cd)$; support, $w_G(ab|cd) = \Big(1 - \prod_{e \in P_G(\{a,b,c,d\})} (1 - s_G(e))\Big)\,\delta_G(ab|cd)$; length, $w_G(ab|cd) = e^{-(l_G(a,b) + l_G(c,d))}\,\delta_G(ab|cd)$; hybrid, the product of the support and length factors times $\delta_G(ab|cd)$.

The support factor is the probability that at least one anchor-path branch is correct if supports are independent probabilities of correctness. The length factor down-weights "long" quartets, whose terminal paths are long and which are most prone to long-branch attraction.

## Depends on

- [Quartet score](../../../../../splits-and-quartets/quartet-support-and-determination-of-trees-by-qu/quartet-score.md)

## Proof depends on

None.

## Remarks

**The source’s claims beyond the statement above.** The unweighted score is the classical quartet support maximized by ASTRAL (Zhang and Mirarab, Introduction).

## Sources

- C. Zhang, S. Mirarab, "Weighting by gene tree uncertainty improves accuracy of quartet-based species trees", Molecular Biology and Evolution (2022), Materials and Methods, Theoretical Results, Eqs. (1)–(5), <https://doi.org/10.1093/molbev/msac215> (PMC9750496).
