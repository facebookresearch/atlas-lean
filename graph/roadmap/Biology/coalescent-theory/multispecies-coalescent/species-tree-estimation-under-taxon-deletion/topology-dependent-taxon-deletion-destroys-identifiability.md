# Topology-dependent taxon deletion destroys identifiability

**Setting.** A species tree on $n$ taxa is [*admissible*](../admissible.md) if each taxon labels exactly one leaf and every internal branch has positive length (in coalescent units); it generates independent gene trees under the multispecies coalescent (MSC), one lineage per species. A [taxon-deletion mechanism](../deletion.md) gives, for each gene tree, the probabilities of the sets of taxa present in the data for that gene, and may depend on the gene tree; the observed data of a gene are its rooted gene tree topology restricted to the present taxa. A species tree estimator, which maps the observed gene trees of $m$ genes to a family of sets of taxa (a topology given by its clusters), is [statistically consistent](../is-consistent.md) if, for every admissible model species tree, the probability that it returns the [unrooted topology](../unrooted-topology.md) of the model tree tends to $1$ as $m \to \infty$.

**Theorem 3.** Let $n \ge 4$. There is a taxon-deletion mechanism, depending on the gene tree topology, such that

1. under every admissible model species tree, all taxa are present for a gene with positive probability;
2. two admissible model [species trees](../species-tree.md) with different unrooted topologies give the same law of the observed gene tree, so the unrooted species tree topology is not identifiable from the data;
3. no species tree estimator is statistically consistent.

## Sources

- M. Nute, J. Chou, E. K. Molloy, T. Warnow, "The performance of coalescent-based species tree estimation methods under models of missing data", BMC Genomics (2018). <https://doi.org/10.1186/s12864-018-4619-8>, PMCID PMC5998899. Section "Theoretical framework", the taxon-deletion models and Theorem 3.
