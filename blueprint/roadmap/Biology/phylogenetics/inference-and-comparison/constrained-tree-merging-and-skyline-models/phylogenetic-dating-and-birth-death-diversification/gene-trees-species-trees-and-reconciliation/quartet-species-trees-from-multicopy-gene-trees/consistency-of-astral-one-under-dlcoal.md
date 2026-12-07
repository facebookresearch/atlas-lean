# Consistency of ASTRAL-one under DLCoal

This page concerns species-tree estimation from multicopy gene trees with the quartet method ASTRAL-one. It asks whether the estimate recovers the true unrooted species tree as the number of gene trees generated under the duplication–loss–coalescent (DLCoal) model grows.

In the duplication–loss–coalescent (DLCoal) model a *locus tree* first evolves inside a rooted species tree $S = (T_S, w_S)$ with branch lengths by a birth–death process of gene duplications and losses; gene lineages then coalesce backwards in time inside the locus tree under the multilocus coalescent, with a newly duplicated locus founded by a single lineage. The result is a gene tree $G$ whose leaves are labelled by species, possibly with several copies per species. Here $T_S$ is the rooted topology of $S$, whose leaves are labelled by the species, and $w_S$ gives the lengths of its edges in coalescent units. The *unrooted topology* of $T_S$ is $T_S$ with its root forgotten.

A *quartet* is an unrooted tree topology with exactly four leaves, and a tree *induces* the quartet obtained by restricting its unrooted topology to four of its leaves. *ASTRAL-one* takes a collection $\mathcal G$ of such gene trees, keeps one copy per species chosen uniformly at random in each tree, and returns the unrooted species tree maximizing the number of induced quartet topologies shared with the input. $|\mathcal G|$ denotes the number of gene trees in $\mathcal G$.

**Theorem.** For any fixed species tree $S$ and gene trees evolving independently in $S$ under DLCoal, the probability that the ASTRAL-one estimate equals the unrooted topology of $T_S$ tends to $1$ as $|\mathcal G| \to \infty$.

## Depends on

- [The multispecies coalescent](../../../../../../coalescent-theory/multispecies-coalescent/gene-tree-prob.md)

## Proof depends on

- [Quartet dominance under DLCoal](quartet-dominance-under-dlcoal.md)

## Expansion

The theorem follows from quartet dominance under DLCoal because quartet-support maximization is consistent whenever, for every four species, the species-tree quartet is the strictly most probable gene quartet.

## Sources

- A. Markin, O. Eulenstein, "Quartet-based inference is statistically consistent under the unified duplication-loss-coalescence model", *Bioinformatics* (2021), Theorem 4.1, <https://doi.org/10.1093/bioinformatics/btab414> (PMC9113308).
