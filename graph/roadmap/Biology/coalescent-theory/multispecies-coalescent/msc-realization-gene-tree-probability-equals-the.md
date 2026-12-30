# The multispecies coalescent as a constructed process

Let $S$ be a well-labelled rooted species tree with nonnegative branch lengths and an infinite root population, as in [the multispecies coalescent](gene-tree-prob.md). Construct a gene genealogy by running independent Kingman coalescents on the branches of $S$, from the leaves to the root: the lineages that leave a branch at its top vertex enter the ancestral population together with those of the sibling branch, and on each branch the lineages coalesce as in [the realized coalescent on one branch](one-species-tree-branch-exit-law-and-merge-order.md).

The law of the cluster set of the resulting gene tree equals the gene tree probability of [the multispecies coalescent](gene-tree-prob.md).

## Depends on

- [Rooted binary species trees](species-tree.md) and [nonnegative branch lengths](nonneg-lengths.md)
- [Kingman's partition rate matrix](../partition-valued-kingman-coalescent/partition-rate.md) and [its rate matrix property](../partition-valued-kingman-coalescent/is-rate-matrix-partition-rate.md)
- [Law of the driving step sequence](../../../Probability/markov-chains/finite-continuous-time-markov-chains/finite-continuous-time-markov-chains-as-path-pro/ctmc-input-measure.md) for each branch
- [Continuous-time Markov chain path](../../../Probability/markov-chains/finite-continuous-time-markov-chains/finite-continuous-time-markov-chains-as-path-pro/ctmc-path.md) of the lineage partition
- [The multispecies coalescent](gene-tree-prob.md): the recursive probability of a gene-tree event

## Proof depends on

- [Measurability of the jump chain](../../../Probability/markov-chains/finite-continuous-time-markov-chains/finite-continuous-time-markov-chains-as-path-pro/measurable-ctmc-jump-chain.md) and [of the jump times](../../../Probability/markov-chains/finite-continuous-time-markov-chains/finite-continuous-time-markov-chains-as-path-pro/measurable-ctmc-jump-time.md)
- [Exit count and merge order on one branch](one-species-tree-branch-exit-law-and-merge-order.md): the joint law for a fixed number of entering lineages
- [Branch step](branch-step.md): the distribution of the updated lineage list and cluster set for a given input
- [Recursive exit law](exit-law.md): the distribution of the lineage count, lineage list and accumulated clusters of a subtree
- [Kingman's holding times and jump chain](../partition-valued-kingman-coalescent/holding-times-and-jump-chain-of-kingman-s-n-coal.md): exponential waiting times and uniform pair choices in the root population

## Expansion

1. The construction as a measurable map from independent per-branch coalescents to gene trees.
2. Agreement of the joint law of the exiting lineages and accumulated clusters with the recursive exit law at each non-root branch.
3. For the [three-species tree](triple.md), agreement with the probabilities of the [matching tree](gene-tree-prob-triple-matching.md) and the discordant trees with cherries [$\{0,2\}$](gene-tree-prob-triple-cherry-02.md) and [$\{1,2\}$](gene-tree-prob-triple-cherry-12.md).
4. In the root population the lineages coalesce to one almost surely.

## Sources

- J. H. Degnan and L. A. Salter, Gene tree distributions under the coalescent process, *Evolution* 59 (2005), 24–37 (gene tree distributions).
- B. Rannala and Z. Yang, Bayes estimation of species divergence times and ancestral population sizes using DNA sequences from multiple loci, *Genetics* 164 (2003), 1645–1656, <https://pubmed.ncbi.nlm.nih.gov/12930768/> (the multispecies coalescent).
