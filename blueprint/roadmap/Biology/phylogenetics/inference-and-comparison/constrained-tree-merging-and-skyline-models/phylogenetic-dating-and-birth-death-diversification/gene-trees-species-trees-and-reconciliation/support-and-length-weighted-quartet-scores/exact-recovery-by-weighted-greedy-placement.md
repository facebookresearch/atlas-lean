# Exact recovery by weighted greedy placement

Weighted ASTRAL builds candidate species trees by inserting taxa one at a time at their best positions, then combines several such trees by dynamic programming. This page asks under which condition on the gene-tree quartet weights this base algorithm still returns a given species tree.

**Setting.** Let $\mathcal G$ be a set of $k$ unrooted gene trees on subsets of a taxon set of size $n$. For $G \in \mathcal G$, $w_G(ab|cd)$ is one of the per-quartet weights (unweighted, support, length or hybrid) of [Weighted quartet score of a species tree](weighted-quartet-score-of-a-species-tree.md). Each of these weights is zero unless $G$ induces the topology $ab|cd$ on $\{a,b,c,d\}$. $W(S, \mathcal G) = \sum_{G \in \mathcal G} \sum_{Q \in \mathcal Q(S)} w_G(S{\restriction}Q)$ is the weighted quartet score of a species tree $S$, where $\mathcal Q(S)$ is the set of sets of four leaves of $S$ and $S{\restriction}Q$ is the topology that $S$ induces on $Q$. The *quartets* $ab|cd$ of a species tree are the topologies it induces on its sets of four leaves, and sums $\sum_G$ run over $G \in \mathcal G$. Removing an internal node of a binary tree splits its taxa into three sets $A|B|C$, the *tripartition* of that node.

The *base algorithm* works in three steps. First, a greedy round starts from an empty tree and inserts the taxa one at a time in a random order. Each taxon goes to the position that maximizes $W$ among all positions on the current tree. The placement step computes this maximum exactly, by a traversal of the current tree with counters kept on the gene-tree nodes (Theorem 3), so the tree after each insertion has the largest $W$ among all trees obtained by placing that taxon on the current tree. Second, this greedy round is repeated for $r$ rounds, giving $r$ full trees, and the tripartitions of their internal nodes are stored with their scores. Third, a dynamic-programming step returns a tree of largest $W$ among the trees each of whose internal nodes has a tripartition found in at least one of the $r$ greedy trees.

**Theorem.** If a species tree $S^*$ satisfies, for each of its quartets $ab|cd$, $\sum_{G} w_G(ab|cd) > \max\Big(\sum_G w_G(ac|bd),\ \sum_G w_G(ad|bc)\Big)$, then the output of the base algorithm ($r$ rounds of greedy placement, each inserting taxa one at a time at the score-maximizing position, followed by the dynamic-programming step that combines the rounds' tripartitions) is $S^*$.

## Depends on

- [Weighted quartet score of a species tree](weighted-quartet-score-of-a-species-tree.md)

## Proof depends on

None.

## Expansion

With weights, the combinatorial shortcut that counts shared quartets at each gene-tree node no longer applies, so the optimization is reorganized around optimal single-taxon placement. By Theorem 3, inserting a new taxon into a fixed backbone at the best of all positions can be done exactly by a traversal with counters, and repeating this greedily gives a heuristic that is nevertheless exact under the condition of Theorem 4. That condition holds with probability tending to one as $k \to \infty$ whenever each per-quartet weighted score is a consistent estimator of the species quartet (a union bound over the $\binom n4$ quartets), which is how consistency of the score transfers to the algorithm.

## Sources

- C. Zhang, S. Mirarab, "Weighting by gene tree uncertainty improves accuracy of quartet-based species trees", Molecular Biology and Evolution (2022), Materials and Methods, "Optimization Algorithm", Theorem 4, <https://doi.org/10.1093/molbev/msac215> (PMC9750496).
