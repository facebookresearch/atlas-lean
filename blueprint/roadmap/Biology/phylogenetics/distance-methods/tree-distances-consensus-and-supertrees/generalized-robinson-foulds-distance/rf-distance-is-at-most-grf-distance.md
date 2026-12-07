# RF distance is at most GRF distance

This page compares the normalized Robinson-Foulds distance and the generalized Robinson-Foulds distance of two rooted phylogenetic trees on the same set of taxa. It asks how the two values are ordered.

Let $T_1, T_2$ be rooted phylogenetic trees on the same taxa, and let $\mathcal C(T)$ be the set of clusters (descendant leaf sets of nodes) of $T$. Write $x \oplus y = (x \setminus y) \cup (y \setminus x)$ for symmetric difference and $U = |\mathcal C(T_1) \cup \mathcal C(T_2)|$. The (normalized) Robinson-Foulds distance is $RF(T_1, T_2) = |\mathcal C(T_1) \oplus \mathcal C(T_2)| / U$, and the **generalized Robinson-Foulds distance** is

$$GRF(T_1, T_2) = \sum_{x \in \mathcal C(T_1)} \sum_{y \in \mathcal C(T_2) \setminus \mathcal C(T_1)} \frac{|x \oplus y|}{U\,|\mathcal C(T_1)|} \;+\; \sum_{x \in \mathcal C(T_1) \setminus \mathcal C(T_2)} \sum_{y \in \mathcal C(T_2)} \frac{|x \oplus y|}{U\,|\mathcal C(T_2)|}.$$

**Lemma.** For trees on the same taxa, $RF(T_1, T_2) \le GRF(T_1, T_2)$.

## Depends on

- [Robinson-Foulds distance](../../../splits-and-quartets/splits-compatibility-ultrametrics-and-upgma/rf-dist.md)
- [Generalized Robinson-Foulds distance is a metric](generalized-robinson-foulds-distance-is-a-metric.md)

## Proof depends on

None.

## Expansion

Every term with $x \ne y$ has $|x \oplus y| \ge 1$, and the inner sums have $|\mathcal C(T_1)|$ and $|\mathcal C(T_2)|$ terms respectively, so $GRF \ge (|\mathcal C(T_2) \setminus \mathcal C(T_1)| + |\mathcal C(T_1) \setminus \mathcal C(T_2)|)/U = RF$.

## Sources

- M. Llabrés, F. Rosselló, G. Valiente, "The generalized Robinson-Foulds distance for phylogenetic trees", Journal of Computational Biology 28(12):1181-1195 (2021), Section 3.2, Lemma 1(a), <https://doi.org/10.1089/cmb.2021.0342>, PMCID PMC8742253.
