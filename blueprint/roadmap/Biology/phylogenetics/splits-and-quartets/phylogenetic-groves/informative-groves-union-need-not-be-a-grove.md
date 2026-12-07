# Informative groves: union need not be a grove

Informative groves are groves for which some partition has a topology assignment that resolves a cross triple, so they can really deliver new information. This page asks whether the union of two informative groves that share a taxon set must still be a grove.

Let $\mathcal S = \{X_1,\dots,X_m\}$ be a set of taxon sets with union $\mathcal L(\mathcal S)$. A **topology assignment** on $\mathcal S$ is a choice of one rooted phylogenetic tree on each $X_i$ such that all these trees are compatible (displayed by a common *supertree*). For a partition $\pi = S_1|\cdots|S_k$ of $\mathcal S$, a **cross triple** is a set $\{x,y,z\}\subseteq\mathcal L(\mathcal S)$ of taxa not all contained in the taxon sets of a single block $S_i$; it is **resolved** if some topology assignment makes all its supertrees display the same rooted tree on $\{x,y,z\}$, and an assignment is *informative* for $\pi$ if it resolves some cross triple. $\mathcal S$ is a **grove** if for every partition $\pi$ of $\mathcal S$ either there is no cross triple with respect to $\pi$ or there is an informative topology assignment with respect to $\pi$.

A grove $\mathcal S$ is **informative** if there is a partition $\pi$ of $\mathcal S$ such that there is an informative topology assignment on $\mathcal S$ with respect to $\pi$. Two groves $\mathcal S_1, \mathcal S_2$ *intersect* if they have a taxon set in common ($\mathcal S_1\cap\mathcal S_2\neq\emptyset$), and their union is the set of taxon sets $\mathcal S_1\cup\mathcal S_2$.

**Proposition.** There are intersecting informative groves whose union is not a grove, so the same failure occurs for informative groves as for groves in general.

## Depends on

- [Cluster system displaying a triplet](../splits-compatibility-ultrametrics-and-upgma/displays-triplet.md)

## Proof depends on

None.

## Sources

- Mareike Fischer, "Mathematical aspects of phylogenetic groves", arXiv (2011). Proposition 3.11. <https://doi.org/10.48550/arXiv.1104.2562>. Published version: Annals of Combinatorics 17(2) (2013), 295–310, <https://doi.org/10.1007/s00026-013-0179-4>; the locator refers to the arXiv version.
