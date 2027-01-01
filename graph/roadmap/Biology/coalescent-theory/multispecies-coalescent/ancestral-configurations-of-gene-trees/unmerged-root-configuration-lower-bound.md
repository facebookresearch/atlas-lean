# Lower bound for the unmerged root configuration

**Lemma (Degnan and Rosenberg, proof of Lemma 4, p. 765).** Let $T$ be a rooted binary species tree on $n\geq 3$ species with one sampled lineage per species. Suppose each of its $n-2$ internal branches below the root has length $t$ with $0\le t\le k$ in coalescent time units, where $k>0$; with [nonnegative lengths](../nonneg-lengths.md) the multispecies coalescent is a probability law on gene trees. Let $p_{n,n}(k)$ be the probability that $n$ lineages in a single population remain distinct for $k$ coalescent time units. Under the multispecies coalescent on $T$, the probability that all $n$ sampled lineages enter the root population still distinct is at least

$$
[p_{n,n}(k)]^{n-2}.
$$

## Depends on

- [Rooted binary species tree with branch lengths](../species-tree.md)
- [Species tree with nonnegative branch lengths](../nonneg-lengths.md)
- [The multispecies coalescent](../gene-tree-prob.md)

## Sources

- J. H. Degnan and N. A. Rosenberg, "Discordance of species trees with their most likely gene trees", PLoS Genetics 2 (2006), e68, <https://doi.org/10.1371/journal.pgen.0020068>, proof of Lemma 4, p. 765.
