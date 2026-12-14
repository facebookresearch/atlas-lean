# Consistency of exact quartet-support maximization for the unrooted species tree

Let $S$ be an unrooted binary species tree on a finite taxon set $X$ with $|X|\ge4$, all internal branch lengths positive in coalescent units, and let $G_1,G_2,\dots$ be independent gene trees, each the true (not estimated) unrooted topology of a locus drawn from the multispecies coalescent on $S$ with one lineage per taxon. For each four-taxon set $q$ with induced internal length $t_q>0$, the resolution $\rho_q$ induced by $S$ has probability $1-\frac23e^{-t_q}$ and each of the other two resolutions has probability $\frac13e^{-t_q}$, so $\rho_q$ is the strict plurality. Let $f_n(q,\rho)$ be the fraction of $G_1,\dots,G_n$ inducing resolution $\rho$ on $q$, and let $\widehat T_n$ be any maximizer of the [total quartet support](quartet-score.md) $\sum_q f_n(q,T|_q)$ over all unrooted binary trees $T$ on $X$. Then almost surely, for all sufficiently large $n$, every such maximizer is isomorphic to $S$ as an unrooted tree on $X$.

The statement concerns the unrooted topology only: quartets do not identify the root. It does not cover estimated gene trees, nor optimization restricted to a constrained search space. When some internal length is $0$, the three resolutions of an affected quartet each have probability $\frac13$ and the binary resolution is not identifiable; that case is excluded. Independence of the loci is needed: if one random gene tree is repeated at every locus, the empirical frequencies are those of a single draw and need not converge to the coalescent probabilities. For four taxa the statement reduces to the four-taxon analogue of [three-species concordance](../../../coalescent-theory/multispecies-coalescent/gene-tree-prob-triple-matching.md).

## Depends on

- [Unrooted binary phylogenetic tree](../../../../Combinatorics/elementary-enumeration/counting-binary-phylogenetic-trees/unrooted-binary-tree.md)
- [Isomorphism of unrooted binary phylogenetic trees](../../../../Combinatorics/elementary-enumeration/counting-binary-phylogenetic-trees/iso.md)
- [Four-taxon subsets](quartets.md)
- [Splits of a taxon set with a two-element side](resolutions.md)
- [Resolution of a taxon set induced by a tree](induces.md)
- [Total quartet support of a tree](quartet-score.md)
- [Strict plurality of the induced resolutions](is-strict-plurality.md)
- [The multispecies coalescent](../../../coalescent-theory/multispecies-coalescent/gene-tree-prob.md)

## Proof depends on

- [Empirical quartet frequencies eventually recover the species quartets](positive-quartet-margin-and-eventual-strict-plur.md)
- [Under strict plurality other topologies have smaller support](quartet-score-lt-of-not-iso.md)
- [Independent taxon deletion commutes with the multispecies coalescent](../../../coalescent-theory/multispecies-coalescent/gene-tree-prob-restrict-clusters.md)
- [No anomalous unrooted quartets, balanced species tree](../../../coalescent-theory/multispecies-coalescent/gene-tree-prob-balanced-split-01.md)
- [Probability of quartet split 02|13 on the balanced tree](../../../coalescent-theory/multispecies-coalescent/gene-tree-prob-balanced-split-02.md)
- [No anomalous unrooted quartets, caterpillar species tree](../../../coalescent-theory/multispecies-coalescent/gene-tree-prob-caterpillar-split-01.md)
- [Probability of quartet split 02|13 on the caterpillar tree](../../../coalescent-theory/multispecies-coalescent/gene-tree-prob-caterpillar-split-02.md)

## Expansion

A proof page combines the two dependencies: the first gives, almost surely, an $n_0$ such that $f_n$ is a strict plurality for $S$ for all $n\ge n_0$; the second then gives $\sum_qf_n(q,T|_q)<\sum_qf_n(q,S|_q)$ for every $T$ not isomorphic to $S$, so every maximizer is isomorphic to $S$.

Complete the proof dependencies of [Empirical quartet frequencies eventually recover the species quartets](positive-quartet-margin-and-eventual-strict-plur.md) and its prerequisites.

Identify the restriction of $S$ to a four-taxon set $q$ as a rooted balanced or caterpillar four-taxon species tree whose unrooted internal branch has length $t_q$; the split-probability pages above need that step to give the probabilities $1-\frac23e^{-t_q}$ and $\frac13e^{-t_q}$ used in the statement.

## Sources

- S. Mirarab, R. Reaz, Md. S. Bayzid, T. Zimmermann, M. S. Swenson and T. Warnow, *ASTRAL: genome-scale coalescent-based species tree estimation*, Bioinformatics 30 (2014), i541–i548 (quartet-support maximization).
- E. S. Allman, J. H. Degnan and J. A. Rhodes, *Identifying the rooted species tree from the distribution of unrooted gene trees under the coalescent*, Journal of Mathematical Biology 62 (2011), 833–862 (quartet identifiability and unrooted quartet probabilities).
