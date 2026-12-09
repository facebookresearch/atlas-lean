# Tripartition decomposition of the weighted score

With weighted quartets, the combinatorial counting used by unweighted ASTRAL is no longer available, so the score has to be computed node by node of the species tree. This page relates the weighted quartet score of a binary species tree to scores attached to the tripartitions that its internal nodes induce.

**Setting.** Let $\mathcal G$ be a set of $k$ unrooted gene trees on subsets of a taxon set of size $n$. For $G \in \mathcal G$, $w_G(ab|cd)$ is one of the per-quartet weights (unweighted, support, length or hybrid) of [Weighted quartet score of a species tree](weighted-quartet-score-of-a-species-tree.md), which is zero unless $G$ induces the topology $ab|cd$ on $\{a,b,c,d\}$. $W(S, \mathcal G) = \sum_{G \in \mathcal G} \sum_{Q \in \mathcal Q(S)} w_G(S{\restriction}Q)$ is the weighted quartet score of a species tree $S$, where $\mathcal Q(S)$ is the set of sets of four leaves of $S$ and $S{\restriction}Q$ the topology that $S$ induces on $Q$. Let $S$ be binary. Removing an internal node $v$ of $S$ splits the taxa into three sets $A$, $B$, $C$, the tripartition $A|B|C$ of $v$, and $T_S$ is the set of tripartitions of the internal nodes of $S$. A quartet of $S$ is *anchored* at the internal nodes of $S$ where the paths among three of its four leaves meet. $L_G$ is the leaf set of $G$, and $W(A|B|C, G)$ is the total weight $w_G(S{\restriction}Q)$ of the quartets $Q$ of $S$ anchored at $v$.

**Lemma.** Each internal node $v$ of a binary $S$ induces a tripartition $A|B|C$ of the taxa, and every quartet of $S$ is anchored at exactly two internal nodes. With $L_G$ the leaf set of $G$,
$$W(A|B|C, G) = \frac12 \sum_{\substack{a \in A \cap L_G\\ b \in B \cap L_G \\ c \in C \cap L_G}} \Big(\sum_{d \in A \cap L_G \setminus\{a\}} w_G(ad|bc) + \sum_{d \in B \cap L_G \setminus\{b\}} w_G(bd|ac) + \sum_{d \in C \cap L_G \setminus\{c\}} w_G(cd|ab)\Big),$$
$$W(S, \mathcal G) = \frac12 \sum_{A|B|C \in T_S}\ \sum_{G \in \mathcal G} W(A|B|C, G),$$
where $T_S$ is the set of tripartitions of $S$.

## Depends on

- [Weighted quartet score of a species tree](weighted-quartet-score-of-a-species-tree.md)

## Proof depends on

None.

## Expansion

The factor $\frac12$ in the decomposition corrects for each quartet being anchored at two nodes of $S$.

## Sources

- C. Zhang, S. Mirarab, "Weighting by gene tree uncertainty improves accuracy of quartet-based species trees", Molecular Biology and Evolution (2022), Materials and Methods, "Optimization Algorithm" (tripartition score), <https://doi.org/10.1093/molbev/msac215> (PMC9750496).
