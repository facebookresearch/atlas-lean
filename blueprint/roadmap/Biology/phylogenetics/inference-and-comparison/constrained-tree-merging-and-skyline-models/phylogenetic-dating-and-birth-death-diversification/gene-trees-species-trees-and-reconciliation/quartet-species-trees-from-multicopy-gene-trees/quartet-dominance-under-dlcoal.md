# Quartet dominance under DLCoal

This page concerns four species whose genes evolve under the duplication–loss–coalescent (DLCoal) model. It asks how the probabilities of the three possible quartet topologies compare on one randomly chosen gene from each species, when the species tree displays one of those quartets.

In the duplication–loss–coalescent (DLCoal) model a *locus tree* first evolves inside a rooted species tree $S = (T_S, w_S)$ with branch lengths by a birth–death process of gene duplications and losses; gene lineages then coalesce backwards in time inside the locus tree under the multilocus coalescent, with a newly duplicated locus founded by a single lineage. The result is a gene tree $G$ whose leaves are labelled by species, possibly with several copies per species. Here $T_S$ is the rooted topology of $S$, whose leaves are labelled by the species, and $w_S$ gives the lengths of its edges in coalescent units.

A *quartet* is an unrooted tree topology with exactly four leaves. For leaves $a,b,c,d$, the quartet $ab|cd$ is the one whose internal edge separates the cherry $\{a,b\}$ from the cherry $\{c,d\}$, and $ac|bd$, $ad|bc$ and $AB|CD$ are named in the same way. A tree *displays* a quartet when its unrooted topology restricted to those four leaves is that quartet, and $ab|cd \in G$ means that $G$ displays $ab|cd$. The probability $\mathbb P$ is taken over the DLCoal process and the random choice of the genes.

**Theorem.** Let $S$ have four leaves and display the quartet $AB|CD$, let $G$ evolve in $S$ under DLCoal, and pick genes $a,b,c,d$ of species $A,B,C,D$ uniformly at random from $G$ (conditioning on their existence). Then

$$\mathbb P[ab|cd \in G] > \mathbb P[ac|bd \in G] = \mathbb P[ad|bc \in G].$$

## Depends on

- [The multispecies coalescent](../../../../../../coalescent-theory/multispecies-coalescent/gene-tree-prob.md)

## Proof depends on

None.

## Expansion

The proof conditions on the locus tree $L$. For any $L$ displaying $ab|cd$, wherever its duplications sit, $\mathbb P[ab|cd \in G \mid L] > \mathbb P[ac|bd \in G \mid L] = \mathbb P[ad|bc \in G \mid L]$. If the root of a balanced $L$ is a duplication, the two pairs are separated by the duplication and $ab|cd$ has probability $1$. Lengthening the internal edge of a caterpillar locus tree only raises the probability of the displayed quartet, since it gives $a$ and $b$ more time to coalesce first. It remains to compare locus-tree topologies. Conditioning on the number of locus lineages at the root speciation of $S$, the duplication–loss process makes locus trees that agree with the species quartet at least as likely as discordant ones, a fact inherited from the consistency proof for the duplication–loss model without coalescence. Treating balanced and caterpillar species trees separately completes the inequality.

## Sources

- A. Markin, O. Eulenstein, "Quartet-based inference is statistically consistent under the unified duplication-loss-coalescence model", *Bioinformatics* (2021), Theorem 4.2, <https://doi.org/10.1093/bioinformatics/btab414> (PMC9113308).
