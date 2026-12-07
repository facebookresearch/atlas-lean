# Connected 2-overlap graph implies grove

The 2-overlap graph of a set of taxon sets records which taxon sets share at least two taxa. This page asks whether connectivity of this graph, a property that is easy to check, is enough to make the set of taxon sets a grove.

Let $\mathcal S = \{X_1,\dots,X_m\}$ be a set of taxon sets with union $\mathcal L(\mathcal S)$. A **topology assignment** on $\mathcal S$ is a choice of one rooted phylogenetic tree on each $X_i$ such that all these trees are compatible (displayed by a common *supertree*). For a partition $\pi = S_1|\cdots|S_k$ of $\mathcal S$, a **cross triple** is a set $\{x,y,z\}\subseteq\mathcal L(\mathcal S)$ of taxa not all contained in the taxon sets of a single block $S_i$; it is **resolved** if some topology assignment makes all its supertrees display the same rooted tree on $\{x,y,z\}$, and an assignment is *informative* for $\pi$ if it resolves some cross triple. $\mathcal S$ is a **grove** if for every partition $\pi$ of $\mathcal S$ either there is no cross triple with respect to $\pi$ or there is an informative topology assignment with respect to $\pi$. The **2-overlap graph** of $\mathcal S$ has the taxon sets of $\mathcal S$ as vertices and joins $X_i$ and $X_j$ when $|X_i\cap X_j|\ge 2$.

**Theorem.** Every set of taxon sets with connected 2-overlap graph is a grove.

## Depends on

- [Cluster system displaying a triplet](../splits-compatibility-ultrametrics-and-upgma/displays-triplet.md)

## Proof depends on

None.

## Expansion

Two taxon sets sharing at least two taxa can be assigned trees that force a resolution of a cross triple across them, and connectivity of the 2-overlap graph propagates this across any partition.

## Sources

- Mareike Fischer, "Mathematical aspects of phylogenetic groves", arXiv (2011). Theorem 3.16 (credited there to Theorem 1.1 of Ané et al.) and Corollary 3.17. <https://doi.org/10.48550/arXiv.1104.2562>. Published version: Annals of Combinatorics 17(2) (2013), 295–310, <https://doi.org/10.1007/s00026-013-0179-4>; the locators refer to the arXiv version.
