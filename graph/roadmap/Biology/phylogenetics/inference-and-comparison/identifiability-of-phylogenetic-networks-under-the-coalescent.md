# Identifiability of phylogenetic networks under the multispecies coalescent

This node records a research direction: which features of networks with gene flow (introgression or admixture) are identifiable from data generated under the multispecies coalescent, beyond the network classes already understood.

## What would settle it

Fix a class of networks and the data type (quartet concordance factors, gene-tree topologies, or metric gene trees) together with the gene-tree model. Then prove an explicit characterization of when two networks in the class give the same distribution of the data, or prove generic identifiability modulo exactly those equivalences, with the exceptional parameter set described. A statement that every network is identifiable is false: the cited work exhibits networks that the data cannot distinguish.

## Status

No cited source poses this question in the form above; it is a research direction motivated by the cited results. This page does not certify the status or novelty of any particular formulation.

Allman, Ané, Baños and Rhodes obtain identifiability results for large subclasses of galled tree-child semidirected networks from quartet concordance factor data under several gene-tree models, with the strongest results from two or more samples per taxon, and give examples in which parts of a network are not identifiable from quartet concordance factors.

This page records a research direction and asserts no theorem or present-status certification.

## Depends on

- [The large-cycle class of galled tree-child networks](large-cycle-galled-tree-child-class.md)

## Proof depends on

- [Quartet concordance factors identify hybrid descendants in an extended large-cycle bloblet](c5-hybrid-descendants-under-nmsc.md)
- [Identifiability of galled tree-child networks from quartet concordance factors](../phylogenetic-networks/galled-trees-and-cluster-networks/identifiability-of-galled-tree-child-networks/identifiability-of-galled-tree-child-networks-from-quartet-concordance-factors.md)

## Expansion

The application of the five-taxon criterion identifies which taxa descend from hybrids in the internal blob of a binary extended bloblet with internal blob in $\mathcal C_5$, from generic one-sample quartet concordance factors under independent inheritance. It does not characterize the full equality relation on networks or their numerical parameters.

For each further case, specify a network class, a gene-tree model, a sampling regime, and the observable data: quartet concordance factors, full gene-tree topologies, or metric gene trees. Characterize exactly when two parameterized networks give equal observations, or prove generic identifiability modulo an explicit equivalence and describe the exceptional parameter set rather than only asserting that it has measure zero. Account for networks with blobs outside the large-cycle class, including the distinct networks with coincident single-sample quartet concordance factors illustrated in Figure 1. Whether those ambiguities persist with more samples or with full topological or metric gene trees is a separate question.

## Sources

- E. S. Allman, C. Ané, H. Baños and J. A. Rhodes, "Beyond level-1: identifiability of a class of galled tree-child networks", Bulletin of Mathematical Biology (2025), abstract and examples, <https://doi.org/10.1007/s11538-025-01545-8>, preprint <https://arxiv.org/abs/2504.21116>
