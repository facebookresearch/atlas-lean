# Triplets mapped to two subtree-bipartitions

This page counts the rooted triplets that two subtree-bipartitions, possibly taken from different trees, have in common. It asks how that count follows from the sizes of the intersections of their parts.

**Setting.** Let $X$ be a taxon set. A rooted triplet is a rooted binary topology on three taxa of $X$, written $a|bc$ or $bc|a$ when $b$ and $c$ are siblings. Each internal node $u$ of a rooted binary tree on taxa in $X$ defines a subtree-bipartition, the pair of taxon sets below the two children of $u$. A triplet is mapped to that subtree-bipartition when its three taxa lie below $u$ and its topology agrees with the subtree below $u$. Let $x = (X_1|X_2)$ and $y = (Y_1|Y_2)$ be two subtree-bipartitions, possibly of different trees: $X_1$ and $X_2$ are the taxon sets below the two children of the node that defines $x$, and $Y_1$ and $Y_2$ are the taxon sets below the two children of the node that defines $y$. A triplet is mapped to both when it is mapped to $x$ and mapped to $y$. For a set $S$, $|S|$ is its number of elements, and $\cap$ denotes intersection. For integers $m_1, m_2 \geq 0$, $N_T(m_1, m_2) = m_1 m_2 (m_1 + m_2 - 2)/2$ is the number of triplets mapped to a subtree-bipartition whose parts have $m_1$ and $m_2$ taxa.

**Lemma.** For subtree-bipartitions $x = (X_1|X_2)$ and $y = (Y_1|Y_2)$, the number of triplets mapped to both is
$$\mathcal M(x, y) = N_T(|X_1\cap Y_1|, |X_2 \cap Y_2|) + N_T(|X_1 \cap Y_2|, |X_2 \cap Y_1|).$$

## Depends on

- [Rooted triplet](../splits-compatibility-ultrametrics-and-upgma/triplet.md)
- [Triplets mapped to one subtree-bipartition](triplets-mapped-to-one-subtree-bipartition.md)

## Proof depends on

- [Triplets mapped to one subtree-bipartition](triplets-mapped-to-one-subtree-bipartition.md)

## Expansion

The two-term formula for $\mathcal M$ counts each shared triplet once, because a triplet $ab|c$ mapped to both bipartitions has $a, b$ in one intersection block and $c$ in the opposite one.

## Sources

- M. Islam, K. Sarker, T. Das, R. Reaz, M. S. Bayzid, "STELAR: a statistically consistent coalescent-based species tree estimation method by maximizing triplet consistency", BMC Genomics 21:136 (2020), Lemma 2 (Eq. 2), <https://doi.org/10.1186/s12864-020-6519-y>, PMCID PMC7011378.
