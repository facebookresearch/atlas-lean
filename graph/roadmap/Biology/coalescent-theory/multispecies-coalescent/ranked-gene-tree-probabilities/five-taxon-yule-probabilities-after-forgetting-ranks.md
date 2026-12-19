# Five-taxon Yule probabilities after forgetting merger ranks

**Lemma (Degnan and Rosenberg, Table 1 and proof of Lemma 4).** Start with five lineages labelled $A,B,C,D,E$ in one population. At each step, choose an unordered pair uniformly from the current lineages and merge it, continuing until one lineage remains. The ordered sequence of mergers is a ranked history. Let $U$ be its rooted, leaf-labelled topology after forgetting the ranks but retaining the tree and its leaf labels. Then

$$
\Pr\bigl(U=(((A,B),(C,D)),E)\bigr)=\frac{1}{90},\qquad
\Pr\bigl(U=(((A,B),C),(D,E))\bigr)=\frac{1}{60}.
$$

Each probability sums over the ranks for the displayed labelling only, not over all labellings of the same shape.

## Depends on

- [Random-joining probability as a fraction of ranked histories](../random-joining-real.md)

## Sources

- J. H. Degnan and N. A. Rosenberg, "Discordance of species trees with their most likely gene trees", PLoS Genetics 2 (2006), e68, <https://doi.org/10.1371/journal.pgen.0020068>, p. 765, Table 1 (five-taxon rows) and proof of Lemma 4.
