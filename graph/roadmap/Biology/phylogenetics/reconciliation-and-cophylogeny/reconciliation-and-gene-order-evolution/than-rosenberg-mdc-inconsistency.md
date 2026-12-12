# Than-Rosenberg inconsistency of minimizing deep coalescences

Choosing the species tree that minimizes the total number of deep coalescences over gene trees is statistically inconsistent under the multispecies coalescent: for some species trees with short internal branches it converges to a wrong topology.

Let $S$ be a species tree with branch lengths in coalescent units and let $k$ gene trees be sampled independently from the multispecies coalescent on $S$, one lineage per species. For a candidate species topology $S'$ and gene tree $g$, let $\mathrm{XL}(g,S')$ be the number of extra lineages (deep coalescences) of the least-cost embedding of $g$ in $S'$; MDC selects $\widehat S_k$ minimizing $\sum_{i\le k}\mathrm{XL}(g_i,S')$.

**Theorem (Than–Rosenberg, 2011).** Under the hypotheses above, there exist species trees $S$ with sufficiently short internal branches for which

$$
\lim_{k\to\infty}\mathbb P\big(\widehat S_k=S\big)=0,
$$

because the expected deep-coalescence cost is minimized by a topology different from $S$ in such zones of branch lengths; for three species MDC is consistent.

## Depends on

- [The multispecies coalescent](../../../coalescent-theory/multispecies-coalescent/gene-tree-prob.md)

## Proof depends on

- [Degnan–Rosenberg probability of the matching caterpillar gene tree](../../../coalescent-theory/multispecies-coalescent/dr-f.md)
- [The multispecies coalescent](../../../coalescent-theory/multispecies-coalescent/gene-tree-prob.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Deep coalescence cost and the MDC criterion.
2. Expected MDC costs under the multispecies coalescent.
3. Construction of zones of inconsistency.

## Sources

- [C. V. Than and N. A. Rosenberg, *Consistency Properties of Species Tree Inference by Minimizing Deep Coalescences*, Journal of Computational Biology (2011)](https://doi.org/10.1089/cmb.2010.0102)
