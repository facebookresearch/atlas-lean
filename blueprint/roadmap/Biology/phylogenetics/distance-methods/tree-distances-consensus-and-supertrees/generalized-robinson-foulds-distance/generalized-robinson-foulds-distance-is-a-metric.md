# Generalized Robinson-Foulds distance is a metric

This page is about the generalized Robinson-Foulds distance between rooted phylogenetic trees whose leaf sets may differ (overlapping taxa). It asks whether this distance has the properties of a metric on such trees.

Let $T_1, T_2$ be rooted phylogenetic trees whose leaf sets $L(T_1), L(T_2)$ may differ (overlapping taxa), and let $\mathcal C(T)$ be the set of clusters (descendant leaf sets of nodes) of $T$; a phylogenetic tree is determined by $\mathcal C(T)$. Write $x \oplus y = (x \setminus y) \cup (y \setminus x)$ for symmetric difference and $U = |\mathcal C(T_1) \cup \mathcal C(T_2)|$. The **generalized Robinson-Foulds distance** is

$$GRF(T_1, T_2) = \sum_{x \in \mathcal C(T_1)} \sum_{y \in \mathcal C(T_2) \setminus \mathcal C(T_1)} \frac{|x \oplus y|}{U\,|\mathcal C(T_1)|} \;+\; \sum_{x \in \mathcal C(T_1) \setminus \mathcal C(T_2)} \sum_{y \in \mathcal C(T_2)} \frac{|x \oplus y|}{U\,|\mathcal C(T_2)|}.$$

**Theorem.** $GRF$ is a metric on rooted phylogenetic trees over arbitrary finite label sets: $GRF(T_1, T_2) = 0$ iff $T_1 = T_2$, it is symmetric, and it satisfies the triangle inequality.

## Depends on

None.

## Proof depends on

None.

## Expansion

The metric property follows from Fujita's construction of a metric on finite sets of sets from a metric on sets, applied to $|x \oplus y|$, together with the fact that trees are determined by their clusters.

## Sources

- M. Llabrés, F. Rosselló, G. Valiente, "The generalized Robinson-Foulds distance for phylogenetic trees", Journal of Computational Biology 28(12):1181-1195 (2021), Section 3.1, Definition 1 and the metric statement after it, <https://doi.org/10.1089/cmb.2021.0342>, PMCID PMC8742253.
