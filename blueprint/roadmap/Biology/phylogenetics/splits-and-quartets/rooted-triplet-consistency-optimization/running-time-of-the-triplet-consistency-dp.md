# Running time of the triplet consistency DP

This page concerns the dynamic program (DP) that solves the maximum triplet consistency problem over an allowed set of subtree-bipartitions. It asks how its total running time grows with the number of taxa, of gene trees and of allowed subtree-bipartitions.

**Setting.** Let $\mathcal G = \{g_1, \dots, g_k\}$ be $k$ rooted binary gene trees on a taxon set $X$ with $|X| = n$. Each internal node of a rooted binary tree defines a subtree-bipartition $(X_1|X_2)$, where $X_1$ and $X_2$ are the taxon sets below its two children, and a rooted triplet is mapped to it when its three taxa lie below the node and its topology agrees with the subtree there. For subtree-bipartitions $x$ and $y$, $\mathcal M(x, y)$ is the number of triplets mapped to both. The triplet consistency score of $x$ is $TC_{\mathcal G}(x) = \sum_{i=1}^{k} \sum_y \mathcal M(x,y)$, where the inner sum runs over all subtree-bipartitions $y$ of gene tree $g_i$. Let $\mathcal{SBP}$ be an allowed set of subtree-bipartitions and $|\mathcal{SBP}|$ its number of elements. For a cluster $A \subseteq X$, the DP sets $V(A) = 0$ if $|A| = 1$ and otherwise

$$V(A) = \max_{(A'|A\setminus A') \in \mathcal{SBP}} \big\{V(A') + V(A \setminus A') + TC_{\mathcal G}(A'|A\setminus A')\big\},$$

where the maximum runs over the subtree-bipartitions in $\mathcal{SBP}$ that split $A$ into $A'$ and $A \setminus A'$, and $V(X)$ is the optimum. $O(\cdot)$ is the usual big-O bound.

**Theorem.** For $k$ gene trees on $n$ taxa and computing $V(X)$ by the DP, the total running time is $O(n^2 k\,|\mathcal{SBP}|^2)$ for an allowed set $\mathcal{SBP}$ of subtree-bipartitions.

## Depends on

- [Rooted triplet](../splits-compatibility-ultrametrics-and-upgma/triplet.md)
- [Triplets mapped to two subtree-bipartitions](triplets-mapped-to-two-subtree-bipartitions.md)
- [Cost of one triplet consistency score](cost-of-one-triplet-consistency-score.md)

## Proof depends on

- [Cost of one triplet consistency score](cost-of-one-triplet-consistency-score.md)

## Sources

- M. Islam, K. Sarker, T. Das, R. Reaz, M. S. Bayzid, "STELAR: a statistically consistent coalescent-based species tree estimation method by maximizing triplet consistency", BMC Genomics 21:136 (2020), Theorem 2 (section Running time analysis), <https://doi.org/10.1186/s12864-020-6519-y>, PMCID PMC7011378.
