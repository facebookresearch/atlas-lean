# A species tree that is not maximally probable has an anomaly zone

**Lemma (Degnan and Rosenberg).** For every $n \ge 4$, a species-tree topology on $n$ taxa that is not [$n$-maximally probable](n-maximally-probable-labelled-topology.md) produces anomalies: there are branch lengths for which, under the [multispecies coalescent](gene-tree-prob.md), some gene-tree topology is strictly more probable than the one matching the species tree.

The branch lengths are taken short. With every internal branch short enough, all coalescences of the gene lineages happen, with high probability, more anciently than the root of the species tree, so the gene lineages are effectively a single ancestral population and the gene tree is distributed as under the Yule model. Its topology is then more likely to be a maximally probable labelled topology than to be the species tree's own, which by hypothesis is not one. The five-taxon [caterpillar](five-taxon-anomaly-zone-for-the-caterpillar-shap.md) and [pseudocaterpillar](five-taxon-anomaly-zone-for-the-pseudocaterpilla.md) shapes are the worked instances of this case.

So among species trees on at least four taxa, only the maximally probable topologies can escape having an anomaly zone, and for $n \in \{5, 6, 7, 8\}$ [they do not escape either](maximally-probable-small-species-trees-have-an-anomaly-zone.md).

## Depends on

- [Maximally probable labelled topology under the Yule model](n-maximally-probable-labelled-topology.md)
- [The multispecies coalescent](gene-tree-prob.md)

## Proof depends on

- [The five-taxon caterpillar species tree has an anomaly zone](five-taxon-anomaly-zone-for-the-caterpillar-shap.md)
- [The five-taxon pseudocaterpillar species tree has an anomaly zone](five-taxon-anomaly-zone-for-the-pseudocaterpilla.md)

## Sources

- J. H. Degnan and N. A. Rosenberg, "Discordance of species trees with their most likely gene trees", *PLoS Genetics* 2 (2006), e68, <https://doi.org/10.1371/journal.pgen.0020068>, Lemma 4 and the overview of its proof.
