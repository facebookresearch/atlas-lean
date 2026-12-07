# Groves are exactly tripartition groves

Groves are defined by a condition on every partition of a set of taxon sets. This page asks whether it is enough to check that condition only on partitions into two or three blocks, which would make the search for groves much shorter.

Let $\mathcal S = \{X_1,\dots,X_m\}$ be a set of taxon sets with union $\mathcal L(\mathcal S)$. A **topology assignment** on $\mathcal S$ is a choice of one rooted phylogenetic tree on each $X_i$ such that all these trees are compatible (displayed by a common *supertree*). For a partition $\pi = S_1|\cdots|S_k$ of $\mathcal S$, a **cross triple** is a set $\{x,y,z\}\subseteq\mathcal L(\mathcal S)$ of taxa not all contained in the taxon sets of a single block $S_i$; it is **resolved** if some topology assignment makes all its supertrees display the same rooted tree on $\{x,y,z\}$, and an assignment is *informative* for $\pi$ if it resolves some cross triple. The **grove condition** for a partition $\pi$ of $\mathcal S$ is that either there is no cross triple with respect to $\pi$ or there is an informative topology assignment with respect to $\pi$. $\mathcal S$ is a **grove** if the grove condition holds for every partition $\pi$ of $\mathcal S$. A **split** of $\mathcal S$ is a partition of $\mathcal S$ into two blocks (a bipartition), and a **tripartition** is a partition of $\mathcal S$ into three blocks.

**Theorem.** $\mathcal S$ is a grove if and only if the grove condition holds for every split (bipartition) and every tripartition of $\mathcal S$.

## Depends on

- [Cluster system displaying a triplet](../splits-compatibility-ultrametrics-and-upgma/displays-triplet.md)

## Proof depends on

None.

## Expansion

Given a cross triple $\{x,y,z\}$ for an arbitrary partition $\pi$, merge the blocks of $\pi$ into at most three groups according to which two of $x, y, z$ they contain (and a group for the rest); $\{x,y,z\}$ is still a cross triple for this coarser split or tripartition, a triple resolved there remains a cross triple for $\pi$, and the same topology assignment resolves it.

## Sources

- Mareike Fischer, "Mathematical aspects of phylogenetic groves", arXiv (2011). Theorem 3.7. <https://doi.org/10.48550/arXiv.1104.2562>. Published version: Annals of Combinatorics 17(2) (2013), 295–310, <https://doi.org/10.1007/s00026-013-0179-4>; the locator refers to the arXiv version.
