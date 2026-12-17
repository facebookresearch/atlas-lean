# Topology-dependent taxon deletion destroys identifiability

**Setting.** A species tree $\mathcal{T}=(T,\Theta)$ on a taxon set $X$ (topology $T$, branch lengths $\Theta$ in coalescent units, every internal branch of positive length, each taxon labelling exactly one leaf) generates i.i.d. gene trees under the multispecies coalescent (MSC). For gene $i$ and taxon $j$ let $Y_{ij}\in\{0,1\}$ indicate that taxon $j$ is present in the data for gene $i$; the observed gene tree is the true gene tree restricted to the present taxa.
- **$M_{\mathrm{iid}}(p)$:** the $Y_{ij}$ are i.i.d. Bernoulli$(p)$, $0<p<1$, independent of the gene trees.
- **$M_{\mathrm{fsc}}(k)$ (full subset coverage):** deletion is i.i.d. across genes and independent of the gene trees, and every set $B$ of at most $k$ taxa satisfies $\Pr[B\subseteq\text{taxa of a random gene}]=p_B>0$. $M_{\mathrm{iid}}$ is a special case.

**Lemma 2 (independent deletion commutes with the coalescent).** If the gene tree and the deletion pattern $Y_i$ of gene $i$ are independent, the observed gene tree has the MSC distribution on the restricted species tree $\mathcal{T}|Y_i$, whichever is generated first.

**Theorem 3.** If $|X| \ge 4$ and taxon deletion may depend on the gene tree topology, there is a dependency structure under which no species tree estimator is statistically consistent.

## Depends on

- [Species tree](../species-tree.md)
- [The multispecies coalescent](../gene-tree-prob.md)

## Expansion

Lemma 2 follows from the memoryless property of coalescence: pruning absent lineages does not change the coalescence law of the remaining lineages inside $\mathcal{T}|Y_i$. For Theorem 3, fix two taxa $a\ne b$ and a species tree $T$ whose unrooted topology changes when $a$ and $b$ are swapped, for instance one with a cherry $\{a,c\}$ with $c \ne b$; such a tree exists because $|X| \ge 4$ (with at most three taxa there is only one unrooted topology, and a constant estimator is consistent). Let gene $i$ keep all taxa if its gene tree is unchanged by swapping $a$ and $b$, and lose all taxa otherwise. Swapping $a$ and $b$ carries the MSC on $T$ to the MSC on the swapped tree $T'$ and leaves this deletion rule unchanged, so the observed data, including the genes with no taxa, have the same distribution under $T$ and $T'$, and the unrooted species tree is not identifiable from the data distribution. Main proves this as `Domains.Biology.PopulationGenetics.TaxonDeletion.exists_deletion_not_isConsistent` ([its page](../exists-deletion-not-is-consistent.md)).

## Sources

- M. Nute, J. Chou, E. K. Molloy, T. Warnow, "The performance of coalescent-based species tree estimation methods under models of missing data", BMC Genomics (2018). <https://doi.org/10.1186/s12864-018-4619-8>, PMCID PMC5998899. Section "Theoretical framework", Lemma 2 and Theorem 3.
