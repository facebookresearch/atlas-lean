# Maximal 2-overlap groves partition a database

In a database of taxon sets one may restrict attention to 2-overlap groves, the subsets whose 2-overlap graph is connected. This page asks how the maximal 2-overlap groves of a database sit inside it, which is the question the grove union conjecture asks for groves.

A **database** $\mathcal D$ is a set of taxon sets. The **2-overlap graph** of a set of taxon sets has these taxon sets as vertices and joins two of them, $X_i$ and $X_j$, when $|X_i\cap X_j|\ge 2$. A set of taxon sets is a **2-overlap grove** if its 2-overlap graph is connected. A 2-overlap grove contained in $\mathcal D$ is *maximal* (within the class of 2-overlap groves) if no further taxon set of $\mathcal D$ can be added keeping the 2-overlap grove property. The maximal 2-overlap groves *partition* $\mathcal D$ if every taxon set of $\mathcal D$ lies in exactly one of them. A connected component of the 2-overlap graph of $\mathcal D$ is identified with the set of taxon sets that are its vertices.

**Proposition.** For every database $\mathcal D$ of taxon sets, within the class of 2-overlap groves the maximal ones partition the database, namely into the connected components of its 2-overlap graph.

## Depends on

None.

## Proof depends on

- [Union of intersecting 2-overlap groves](union-of-intersecting-2-overlap-groves.md)
- [Equivalence of the three grove union properties](equivalence-of-the-three-grove-union-properties.md)

## Sources

- Mareike Fischer, "Mathematical aspects of phylogenetic groves", arXiv (2011). Section 3.5, paragraph after Theorem 3.18, and Section 4. <https://doi.org/10.48550/arXiv.1104.2562>. Published version: Annals of Combinatorics 17(2) (2013), 295–310, <https://doi.org/10.1007/s00026-013-0179-4>; the locators refer to the arXiv version.
