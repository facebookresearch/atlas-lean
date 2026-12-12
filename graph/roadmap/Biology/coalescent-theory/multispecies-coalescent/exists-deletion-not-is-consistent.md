# Topology-dependent taxon deletion destroys identifiability

**Topology-dependent taxon deletion destroys identifiability** (Nute, Chou, Molloy and
Warnow 2018, Theorem 3). Let gene trees evolve independently under the multispecies coalescent
(one lineage per species) on a species tree on `n ≥ 4` taxa, and let the data of each gene be its
rooted gene tree topology restricted to the taxa present for that gene. There is a
taxon-deletion mechanism `D`, which depends on the gene tree topology, such that

* under every model species tree (`Admissible`: each taxon labels exactly one leaf, every
  internal branch has positive length), all taxa are present for a gene with positive
  probability (`fullDataProb`);
* two model species trees with different unrooted topologies give the same law of the observed
  gene tree (`obsProb`): the unrooted species tree topology is not identifiable from the data;
* no species tree estimator is statistically consistent (`IsConsistent`).
