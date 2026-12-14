# Gene trees restricted to a taxon subset follow the induced species tree

Let $\sigma^+$ be a rooted metric species tree on a taxon set $X$, with internal edge lengths in coalescent units, and consider the multispecies coalescent with one lineage sampled per taxon. Allman, Degnan and Rhodes (2011, Lemma 5) show that for every subset $S \subseteq X$ the distribution of the gene tree restricted to $S$ is the multispecies coalescent distribution of the species tree $\sigma^+(S)$ induced on $S$: summing the gene tree probabilities on $X$ over all gene trees whose restriction to $S$ is a given tree gives that tree's probability on $\sigma^+(S)$, where an edge of $\sigma^+(S)$ has as length the sum of the lengths of the edges of $\sigma^+$ that it replaces. For four-taxon subsets, the resulting quartet concordance factors $\bigl(1 - \frac23 e^{-t}, \frac13 e^{-t}, \frac13 e^{-t}\bigr)$, with $t$ the internal edge length of the induced unrooted quartet, are stated in [quartet concordance factors depend only on the unrooted quartet network](../quartet-concordance-factors-depend-only-on-the-unrooted-quartet-network.md).

## Depends on

- [Species tree](../species-tree.md)
- [Restrict Tree](../restrict-tree.md)
- [Gene Tree](../gene-tree.md)
- [Unrooted Topology](../unrooted-topology.md)
- [The multispecies coalescent](../gene-tree-prob.md)

## Proof depends on

- [Independent taxon deletion commutes with the multispecies coalescent](../gene-tree-prob-restrict-clusters.md), applied to the event that the gene tree's unrooted topology restricts to $T'$
- [Restrict Clusters](../restrict-clusters.md)
- Allman, Degnan and Rhodes, Section 4.3, the observation immediately before Lemma 5.

## Expansion

1. Show that unrooting commutes with restriction: the [unrooted topology](../unrooted-topology.md) of the [restricted gene tree](../restrict-clusters.md) on $S$ is $T(S)$, where $T$ is the unrooted topology of the gene tree on $X$. With this step the identity is the [taxon-deletion lemma](../gene-tree-prob-restrict-clusters.md) applied to the set of rooted gene trees whose unrooted topology is $T'$.
2. Extend the statement to $|S|<3$: the [restricted species tree](../restrict-tree.md) is defined for every $S$ (none when $S$ is empty), but unrooted binary gene trees on fewer than three taxa need a stated convention.

## Remarks

The source's claims beyond the statement above.

> While we state the lemma for unrooted gene trees, there is of course a similar statement for the distribution of rooted gene trees.

— Allman, Degnan and Rhodes, Section 4.3, immediately before Lemma 5.

## Sources

- E. S. Allman, J. H. Degnan and J. A. Rhodes, Identifying the rooted species tree from the distribution of unrooted gene trees under the coalescent, J. Math. Biol. 62 (2011; online 2010), 833–862, Lemma 5. <https://doi.org/10.1007/s00285-010-0355-7>

Section 1, on unrooted gene trees:

> the event that a particular unrooted topological gene tree is observed can be regarded as the event that any of its rooted versions occurs at that locus. [...] The probability of an $n$-leaf unrooted gene tree is therefore the sum of $2n-3$ rooted gene tree probabilities, and the unrooted gene tree probabilities form a well-defined probability distribution.
