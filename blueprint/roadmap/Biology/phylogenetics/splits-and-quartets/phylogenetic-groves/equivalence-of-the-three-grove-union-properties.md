# Equivalence of the three grove union properties

The grove union conjecture of Ané et al. names three properties of groves in a database of taxon sets. The first is about how maximal groves cover the database, the second about how groves combine, and the third about how maximal groves meet. This page asks how the three properties relate to each other.

Let $\mathcal S = \{X_1,\dots,X_m\}$ be a set of taxon sets with union $\mathcal L(\mathcal S)$. A **topology assignment** on $\mathcal S$ is a choice of one rooted phylogenetic tree on each $X_i$ such that all these trees are compatible (displayed by a common *supertree*). For a partition $\pi = S_1|\cdots|S_k$ of $\mathcal S$, a **cross triple** is a set $\{x,y,z\}\subseteq\mathcal L(\mathcal S)$ of taxa not all contained in the taxon sets of a single block $S_i$; it is **resolved** if some topology assignment makes all its supertrees display the same rooted tree on $\{x,y,z\}$, and an assignment is *informative* for $\pi$ if it resolves some cross triple. $\mathcal S$ is a **grove** if for every partition $\pi$ of $\mathcal S$ either there is no cross triple with respect to $\pi$ or there is an informative topology assignment with respect to $\pi$.

A **database** $\mathcal D$ is a set of taxon sets, and a grove in $\mathcal D$ is a subset of $\mathcal D$ that is a grove. A grove in a database $\mathcal D$ is *maximal* if no further taxon set of $\mathcal D$ can be added keeping the grove property. Two groves $\mathcal S_1, \mathcal S_2$ *intersect* if they have a taxon set in common ($\mathcal S_1\cap\mathcal S_2\neq\emptyset$), and are *disjoint* otherwise. The maximal groves of $\mathcal D$ *partition* it if every taxon set of $\mathcal D$ lies in exactly one maximal grove.

**Lemma.** The statements "the maximal groves of a database partition it", "the union of two intersecting groves is a grove" and "two distinct maximal groves are disjoint" are equivalent.

## Depends on

- [Cluster system displaying a triplet](../splits-compatibility-ultrametrics-and-upgma/displays-triplet.md)

## Proof depends on

None.

## Expansion

The three statements are equivalent by elementary arguments on maximality.

## Sources

- Mareike Fischer, "Mathematical aspects of phylogenetic groves", arXiv (2011). Lemma 3.8. <https://doi.org/10.48550/arXiv.1104.2562>. Published version: Annals of Combinatorics 17(2) (2013), 295–310, <https://doi.org/10.1007/s00026-013-0179-4>; the locator refers to the arXiv version.
