# Union of intersecting groves need not be a grove

The grove union conjecture asks whether groves in a database of taxon sets behave well under union, so that maximal groves are easy to find. This page answers whether the conjecture holds, by asking what the union of two groves that share a taxon set can be.

Let $\mathcal S = \{X_1,\dots,X_m\}$ be a set of taxon sets with union $\mathcal L(\mathcal S)$. A **topology assignment** on $\mathcal S$ is a choice of one rooted phylogenetic tree on each $X_i$ such that all these trees are compatible (displayed by a common *supertree*). For a partition $\pi = S_1|\cdots|S_k$ of $\mathcal S$, a **cross triple** is a set $\{x,y,z\}\subseteq\mathcal L(\mathcal S)$ of taxa not all contained in the taxon sets of a single block $S_i$; it is **resolved** if some topology assignment makes all its supertrees display the same rooted tree on $\{x,y,z\}$, and an assignment is *informative* for $\pi$ if it resolves some cross triple. $\mathcal S$ is a **grove** if for every partition $\pi$ of $\mathcal S$ either there is no cross triple with respect to $\pi$ or there is an informative topology assignment with respect to $\pi$.

A **database** $\mathcal D$ is a set of taxon sets, and a grove in $\mathcal D$ is a subset of $\mathcal D$ that is a grove. A grove in a database $\mathcal D$ is *maximal* if no further taxon set of $\mathcal D$ can be added keeping the grove property. Two groves $\mathcal S_1, \mathcal S_2$ *intersect* if they have a taxon set in common ($\mathcal S_1\cap\mathcal S_2\neq\emptyset$), and are *disjoint* otherwise. The three statements of the grove union conjecture are: (P1) the maximal groves of a database partition it, that is, every taxon set of the database lies in exactly one maximal grove; (P2) the union of two intersecting groves is a grove; (P3) two distinct maximal groves are disjoint.

**Proposition.** For the statements (P1), (P2) and (P3), all three are false in general: there are intersecting groves whose union is not a grove.

## Depends on

- [Cluster system displaying a triplet](../splits-compatibility-ultrametrics-and-upgma/displays-triplet.md)

## Proof depends on

- [Equivalence of the three grove union properties](equivalence-of-the-three-grove-union-properties.md)

## Expansion

An explicit small family of taxon sets gives two intersecting groves whose union has a partition with cross triples none of which any compatible assignment can resolve.

## Sources

- Mareike Fischer, "Mathematical aspects of phylogenetic groves", arXiv (2011). Proposition 3.9. <https://doi.org/10.48550/arXiv.1104.2562>. Published version: Annals of Combinatorics 17(2) (2013), 295–310, <https://doi.org/10.1007/s00026-013-0179-4>; the locator refers to the arXiv version.
