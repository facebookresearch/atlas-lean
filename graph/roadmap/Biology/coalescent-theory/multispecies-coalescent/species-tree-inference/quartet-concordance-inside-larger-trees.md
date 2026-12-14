# Unrooted gene-tree probabilities marginalize to the induced species tree

Let $X$ be a finite set of taxa and let $\sigma^+=(\psi^+,\lambda^+)$ be a rooted, binary, leaf-labeled metric [species tree](../species-tree.md) on $X$. Here $\psi^+$ is its topological tree and $\lambda^+$ assigns a strictly positive length to each internal edge, in coalescent units.

Let $S\subseteq X$ satisfy $|S|\geq 3$, and let $\sigma^+(S)$ be the [species tree restricted to the taxa](../restrict-tree.md) $S$. For $Y=X$ or $Y=S$, let $\mathcal T_Y$ be the collection of all unrooted, binary, leaf-labeled topological [gene trees](../gene-tree.md) for the taxa $Y$; lower-case taxon labels correspond to upper-case gene leaf labels. For $T\in\mathcal T_X$, write $T(S)$ for the unrooted tree induced on $S$: the minimal subtree with leaves in $S$, with all nodes of degree 2 suppressed.

For a rooted metric species tree $\rho$ with strictly positive internal edge lengths and an unrooted topological gene tree $V$ for its taxa, $\mathbb P_\rho(V)$ is the probability, under [the multispecies coalescent](../gene-tree-prob.md) with one individual sampled per taxon, that the gene tree's [unrooted topology](../unrooted-topology.md) is $V$: the sum of the probabilities of the rooted gene trees with unrooted topology $V$.

For every $T'\in\mathcal T_S$,

$$
\mathbb P_{\sigma^+(S)}(T')
=
\sum_{\substack{T\in\mathcal T_X\\T(S)=T'}}
\mathbb P_{\sigma^+}(T).
$$

For four-taxon subsets, the resulting quartet concordance factors are stated in [quartet concordance factors depend only on the unrooted quartet network](../quartet-concordance-factors-depend-only-on-the-unrooted-quartet-network.md).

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

- E. S. Allman, J. H. Degnan and J. A. Rhodes, Identifying the rooted species tree from the distribution of unrooted gene trees under the coalescent, J. Math. Biol. 62 (2011; online 2010), 833–862, Section 1 (the probability of an unrooted gene tree), Section 2 (Notation: coalescent units, induced trees), Section 3 (The multispecies coalescent model), and Section 4.3, Lemma 5 and its preceding observation. <https://doi.org/10.1007/s00285-010-0355-7> Locators refer to the [arXiv copy](https://arxiv.org/abs/0912.4472).

Section 1, on unrooted gene trees:

> the event that a particular unrooted topological gene tree is observed can be regarded as the event that any of its rooted versions occurs at that locus. [...] The probability of an $n$-leaf unrooted gene tree is therefore the sum of $2n-3$ rooted gene tree probabilities, and the unrooted gene tree probabilities form a well-defined probability distribution.
