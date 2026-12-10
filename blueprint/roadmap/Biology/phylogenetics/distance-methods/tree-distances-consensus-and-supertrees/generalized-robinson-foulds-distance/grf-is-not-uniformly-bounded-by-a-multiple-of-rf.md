# GRF is not uniformly bounded by a multiple of RF

This page asks whether the generalized Robinson-Foulds distance of two rooted phylogenetic trees on a common taxon set can be bounded by a fixed multiple of their normalized Robinson-Foulds distance, for any number of leaves.

Let $T_1, T_2$ be rooted phylogenetic trees on a common taxon set, and let $\mathcal C(T)$ be the set of clusters (descendant leaf sets of nodes) of $T$. Write $x \oplus y = (x \setminus y) \cup (y \setminus x)$ for symmetric difference and $U = |\mathcal C(T_1) \cup \mathcal C(T_2)|$. The (normalized) Robinson-Foulds distance is $RF(T_1, T_2) = |\mathcal C(T_1) \oplus \mathcal C(T_2)| / U$, and the **generalized Robinson-Foulds distance** is

$$GRF(T_1, T_2) = \sum_{x \in \mathcal C(T_1)} \sum_{y \in \mathcal C(T_2) \setminus \mathcal C(T_1)} \frac{|x \oplus y|}{U\,|\mathcal C(T_1)|} \;+\; \sum_{x \in \mathcal C(T_1) \setminus \mathcal C(T_2)} \sum_{y \in \mathcal C(T_2)} \frac{|x \oplus y|}{U\,|\mathcal C(T_2)|}.$$

The caterpillar $K_n$ with $n$ leaves is the rooted binary tree whose internal nodes form a path $w_1, \dots, w_{n-1}$ from the root $w_1$ to the parent $w_{n-1}$ of its only cherry. For $i = 1, \dots, n-2$ the node $w_i$ has a leaf child labelled $i$, and $w_{n-1}$ has leaf children labelled $n-1$ and $n$. So its clusters are $\{j, j+1, \dots, n\}$ for $j = 1, \dots, n-1$ and the singletons $\{j\}$ for $j = 1, \dots, n$. The tree $K_n(2)$ is obtained from $K_n$ by contracting the arc $(w_1, w_2)$ from its root to its internal child, so its clusters are those of $K_n$ except $\{2, \dots, n\}$.

**Lemma.** There is no constant $C$ with $GRF(T_1, T_2) \le C \cdot RF(T_1, T_2)$ for all pairs of trees on a common taxon set: for the caterpillar $K_n$ and the tree $K_n(2)$ obtained by contracting the arc from its root to its internal child,

$$GRF(K_n, K_n(2)) = \frac{3(n^2 - 3n + 4)}{4(2n-1)(n-1)}, \qquad RF(K_n, K_n(2)) = \frac{1}{2n-1},$$

whose ratio $\tfrac{3(n^2 - 3n + 4)}{4(n-1)}$ is unbounded.

So $GRF$ and $RF$ are equivalent on each fixed taxon set but not uniformly in the number of leaves.

## Depends on

- [Robinson-Foulds distance](../../../splits-and-quartets/splits-compatibility-ultrametrics-and-upgma/rf-dist.md)
- [Generalized Robinson-Foulds distance is a metric](generalized-robinson-foulds-distance-is-a-metric.md)

## Proof depends on

None.

## Expansion

$K_n$ and $K_n(2)$ differ in the single cluster $\{2, \dots, n\}$. That cluster is far, in symmetric difference, from most other clusters of $K_n$, so $GRF$ stays bounded away from 0 while $RF$ is $1/(2n-1)$.

## Sources

- M. Llabrés, F. Rosselló, G. Valiente, "The generalized Robinson-Foulds distance for phylogenetic trees", Journal of Computational Biology 28(12):1181-1195 (2021), Section 3.2, Lemma 1(b) and Example 1, <https://doi.org/10.1089/cmb.2021.0342>, PMCID PMC8742253.
