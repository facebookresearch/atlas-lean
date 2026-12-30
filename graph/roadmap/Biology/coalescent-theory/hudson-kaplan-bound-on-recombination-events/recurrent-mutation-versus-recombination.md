# Recurrent mutation can mimic recombination in the four-gamete test

Under the infinite-sites model each site mutates at most once in the history of the sample, so on a single genealogy every pair of sites is compatible and shows at most three of the four two-site haplotypes; observing all four gametes then implies a recombination between the sites, and Hudson and Kaplan's $R_m$ counts the recombination events that can be parsimoniously inferred in this way (Hudson and Kaplan 1985, Abstract). With recurrent or back mutation a single genealogy can produce all four gametes. For example, take four sequences with genealogy $((a, b), (c, d))$, let the first site mutate once on the branch above the cherry $\{a, b\}$, and let the second site mutate twice, once on the pendant branch to $a$ and once on the pendant branch to $c$. Writing derived alleles as $1$, the haplotypes are $a = 11$, $b = 10$, $c = 01$ and $d = 00$: all four gametes, with no recombination. Hence a positive $R_m$ is evidence of recombination only under a model without homoplasy; under a finite-sites mutation model it also reflects repeated mutation at the same site.

## Depends on

- [Four-gamete condition for two sites](four-gametes.md)
- [Hudson and Kaplan's $R_m$](rm.md)
- [$R_m$ is a lower bound on the size of a valid breakpoint set](rm-le-card-of-is-breakpoint-set.md)
- [Perfect phylogeny and the four-gamete condition](../../phylogenetics/splits-and-quartets/splits-compatibility-ultrametrics-and-upgma/exists-perfect-phylogeny-iff.md)
- [Mutation counts for two sites on a single tree](../../phylogenetics/inference-and-comparison/phylogenetic-network-identifiability-and-geometry/pairwise-homoplasy-index-test-for-recombination/joint-history-costs.md)
- [Probability of repeated mutation at one site on a fixed genealogy](repeated-mutation-at-one-site.md)

## Proof depends on

- [Compatibility of binary characters and the four-gamete test](../../phylogenetics/splits-and-quartets/splits-compatibility-ultrametrics-and-upgma/compatible-iff-not-four-gametes.md)
- [Hudson and Kaplan's bound for tree-like blocks](rm-le-card-of-nested-or-disjoint.md)
- [A valid breakpoint set with exactly $R_m$ elements](exists-is-breakpoint-set-card-eq-rm.md)

## Sources

- R. R. Hudson and N. L. Kaplan, Statistical properties of the number of recombination events in the history of a sample of DNA sequences, Genetics 111 (1985), 147–164, Abstract. <https://doi.org/10.1093/genetics/111.1.147>
- A. Ignatieva, R. B. Lyngsø, P. A. Jenkins and J. Hein, *KwARG: parsimonious reconstruction of ancestral recombination graphs with recurrent mutation*, Bioinformatics 37 (2021), 3277–3284 (PMC8504621, version 1), §2.2, first paragraph, for the four-gamete test and the alternative explanation by recurrent mutation, and §2.2.2, following equation (1), for the infinite-sites assumption behind the Hudson–Kaplan bound.
