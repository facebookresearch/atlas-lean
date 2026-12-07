# Unrooted species tree identifiable from splits

This page concerns what the probabilities of splits on gene trees reveal about the species tree under the multispecies coalescent. It asks whether these split probabilities alone determine the unrooted topology of the species tree.

Let $\sigma = (\psi,\lambda)$ be a species tree on taxa $\mathcal X$ (a rooted topological tree, not necessarily binary, with leaves bijectively labelled by $\mathcal X$) with topology $\psi$ and positive internal edge lengths $\lambda$ (coalescent units), and let gene trees arise under the multispecies coalescent on $\sigma$. Each unrooted topological gene tree $T$ has one leaf for each taxon, labelled by that taxon. Write $\mathbb P_\sigma(T)$ for the probability of $T$ under the multispecies coalescent on $\sigma$.

A **split** $A \mid B$ of the leaf set is a bipartition of it into two nonempty sets $A$ and $B$. A gene tree $T$ **displays** $A \mid B$ when deleting one edge of $T$ separates its leaves into $A$ and $B$. The **gene-tree split probability** of $A \mid B$ is $\mathbb P_\sigma(A \mid B) = \sum_{T \text{ displaying } A \mid B} \mathbb P_\sigma(T)$. The unrooted species tree topology is **identifiable** from these probabilities when any two species trees with the same split probabilities for all splits have the same unrooted topology.

The theorem combines [Split probabilities determine USTAR distances](split-probabilities-determine-ustar-distances.md) with [Exact fit of the expected USTAR dissimilarity](exact-fit-of-the-expected-ustar-dissimilarity.md).

**Theorem.** For species trees $\sigma = (\psi,\lambda)$, the unrooted species tree topology is identifiable from gene-tree split probabilities under the multispecies coalescent.

## Sources

- Elizabeth S. Allman, James H. Degnan, John A. Rhodes, "Species Tree Inference from Gene Splits by Unrooted STAR Methods", IEEE/ACM Transactions on Computational Biology and Bioinformatics 15 (2018), 337–342, <https://doi.org/10.1109/tcbb.2016.2604812>. Published version of arXiv:1604.05364, cited next; locators there refer to the arXiv version.
- Elizabeth S. Allman, James H. Degnan, John A. Rhodes, "Species tree inference from gene splits by Unrooted STAR methods", arXiv (2016). Corollary 5.2. <https://doi.org/10.48550/arXiv.1604.05364>
