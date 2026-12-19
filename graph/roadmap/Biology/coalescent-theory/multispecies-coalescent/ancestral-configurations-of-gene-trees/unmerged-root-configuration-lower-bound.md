# Lower bound for the unmerged root configuration

**Lemma (Degnan and Rosenberg, proof of Lemma 4, p. 765).** Let $T$ be a rooted binary species tree on $n\geq 3$ species with one sampled lineage per species. Suppose each of its $n-2$ internal branches below the root is at most $k$ coalescent time units long, where $k>0$. Let $p_{n,n}(k)$ be the probability that $n$ lineages in a single population remain distinct for $k$ coalescent time units. Under the multispecies coalescent on $T$, the probability that all $n$ sampled lineages enter the root population still distinct is at least

$$
[p_{n,n}(k)]^{n-2}.
$$

## Depends on

- [Rooted binary species tree with branch lengths](../species-tree.md)
- [The multispecies coalescent](../gene-tree-prob.md)

## Sources

- J. H. Degnan and N. A. Rosenberg, "Discordance of species trees with their most likely gene trees", PLoS Genetics 2 (2006), e68, <https://doi.org/10.1371/journal.pgen.0020068>, proof of Lemma 4, p. 765.
