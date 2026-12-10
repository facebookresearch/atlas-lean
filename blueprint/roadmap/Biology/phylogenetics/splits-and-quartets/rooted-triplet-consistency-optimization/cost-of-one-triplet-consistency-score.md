# Cost of one triplet consistency score

This page concerns the triplet consistency score of one subtree-bipartition, the number of gene-tree triplets mapped to it. It asks how the cost of computing this score grows with the number of taxa and the number of gene trees.

**Setting.** Let $\mathcal G = \{g_1, \dots, g_k\}$ be $k$ rooted binary gene trees on a taxon set $X$ with $|X| = n$. Each internal node of a rooted binary tree defines a subtree-bipartition $(X_1|X_2)$, where $X_1$ and $X_2$ are the taxon sets below its two children, and a rooted triplet is mapped to it when its three taxa lie below the node and its topology agrees with the subtree there. For subtree-bipartitions $x$ and $y$, $\mathcal M(x, y)$ is the number of triplets mapped to both. The triplet consistency score of $x$ is $TC_{\mathcal G}(x) = \sum_{i=1}^{k} \sum_y \mathcal M(x,y)$, where the inner sum runs over all subtree-bipartitions $y$ of gene tree $g_i$. $O(\cdot)$ is the usual big-O bound.

**Lemma.** For $k$ gene trees on $n$ taxa and a subtree-bipartition $x$, the triplet consistency score $TC_{\mathcal G}(x)$ is computable in $O(n^2 k)$ time.

## Depends on

- [Rooted triplet](../splits-compatibility-ultrametrics-and-upgma/triplet.md)
- [Triplets mapped to two subtree-bipartitions](triplets-mapped-to-two-subtree-bipartitions.md)

## Proof depends on

- [Triplets mapped to two subtree-bipartitions](triplets-mapped-to-two-subtree-bipartitions.md)

## Sources

- M. Islam, K. Sarker, T. Das, R. Reaz, M. S. Bayzid, "STELAR: a statistically consistent coalescent-based species tree estimation method by maximizing triplet consistency", BMC Genomics 21:136 (2020), Lemma 3 (section Running time analysis), <https://doi.org/10.1186/s12864-020-6519-y>, PMCID PMC7011378.
