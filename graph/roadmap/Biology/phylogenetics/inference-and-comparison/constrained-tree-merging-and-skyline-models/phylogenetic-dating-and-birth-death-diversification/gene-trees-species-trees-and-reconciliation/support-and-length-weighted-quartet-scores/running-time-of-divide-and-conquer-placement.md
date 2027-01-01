# Running time of divide-and-conquer placement

Weighted ASTRAL's divide-and-conquer procedure places most taxa on a small backbone tree, but taxa that stray from their backbone branch make its cost hard to bound. This page asks how fast the procedure runs, in the number of taxa and genes, when the gene-tree quartet weights favour the species tree's quartets.

**Setting.** Let $\mathcal G$ be a set of $k$ unrooted gene trees on subsets of a taxon set of size $n$. For $G \in \mathcal G$, $w_G(ab|cd)$ is one of the per-quartet weights (unweighted, support, length or hybrid) of [Weighted quartet score of a species tree](weighted-quartet-score-of-a-species-tree.md), and sums $\sum_G$ run over $G \in \mathcal G$. The *quartets* $ab|cd$ of a species tree are the topologies it induces on its sets of four leaves. The divide-and-conquer version works as follows. It builds a backbone tree on $m = \lceil \sqrt n \rceil$ randomly chosen taxa with the base greedy placement algorithm of [Exact recovery by weighted greedy placement](exact-recovery-by-weighted-greedy-placement.md), and then places each remaining taxon at its score-maximizing position on the backbone. Taxa placed on the same backbone branch are grouped and placed sequentially onto the backbone, and taxa that leave their branch are set aside as orphans. The resulting trees are merged along the shared backbone, and the orphans are placed at the end. The height of a gene tree is the number of nodes on its longest path from the root of its traversal to a leaf, and $\epsilon > 0$ is an arbitrarily small constant in the exponent.

**Theorem.** When a species tree $S^*$ satisfies the condition of [Exact recovery by weighted greedy placement](exact-recovery-by-weighted-greedy-placement.md), $\sum_{G} w_G(ab|cd) > \max\Big(\sum_G w_G(ac|bd),\ \sum_G w_G(ad|bc)\Big)$ for each of its quartets $ab|cd$, the divide-and-conquer version runs in time $O(n^{1.5 + \epsilon} k H)$ with high probability, $H$ the average gene-tree height (Theorem 5).

## Depends on

- [Weighted quartet score of a species tree](weighted-quartet-score-of-a-species-tree.md)
- [Exact recovery by weighted greedy placement](exact-recovery-by-weighted-greedy-placement.md)

## Proof depends on

None.

## Sources

- C. Zhang, S. Mirarab, "Weighting by gene tree uncertainty improves accuracy of quartet-based species trees", Molecular Biology and Evolution (2022), Materials and Methods, "DAC Algorithm", Theorem 5, <https://doi.org/10.1093/molbev/msac215> (PMC9750496).
