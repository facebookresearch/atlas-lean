# ARG-Needle

ARG-Needle (Zhang, Biddanda, Gunnarsson, Cooper and Palamara 2023) builds an ancestral recombination graph by threading one haploid sample at a time onto the graph of the samples already added. For each new sample it (1) shortlists candidate close relatives among the threaded samples by genotype hashing, matching "words" of the genome exactly; (2) estimates the pairwise coalescence times between the new sample and each candidate along the genome with ASMC, a coalescent hidden Markov model; and (3) forms a threading instruction that gives, at each position, the closest candidate and the minimum time, and attaches the new sample to that candidate's ancestral lineage at that time. After all samples are threaded, a postprocessing step called ARG normalization refines the node times by a monotonically increasing map matched to node-time quantiles under the demographic prior; it preserves the time ordering of nodes and so does not alter the topology (Methods). The output is a single estimated graph. The source refers to the Methods and its Supplementary Note 1 for theoretical guarantees and properties of the algorithm, and evaluates the accuracy of the reconstruction on simulated data; this page states no accuracy guarantee.

## Depends on

- [ARG-Needle threading instruction](arg-needle-threading-instruction.md)
- [ARG-Needle insertion in a marginal tree](arg-needle-marginal-tree-insertion.md)
- [ARG-Needle normalization of node times](arg-needle-normalization.md)

## Proof depends on

- [Genome ARGs: interval-annotated inheritance graphs and their local trees](../genome-arg-interval-annotated-inheritance-graph.md)
- [ASMC hidden Markov model for pairwise coalescence times](../ascertained-sequentially-markovian-coalescent/asmc-hidden-markov-model-for-pairwise-coalescence-times.md)

## Expansion

1. Validity of the graph after each insertion: every marginal tree remains a tree on the threaded samples, with parents older than children.
2. Genealogy-based association tests and other statistics beyond the [ARG genetic relationship matrix](../genealogy-based-complex-trait-analysis/arg-grm-as-expected-sequence-grm.md) and [ARG total variation distance](../genealogy-based-complex-trait-analysis/arg-total-variation-distance.md), as separate statements.

## Sources

- B. C. Zhang, A. Biddanda, Á. F. Gunnarsson, F. Cooper and P. F. Palamara, Biobank-scale inference of ancestral recombination graphs enables genealogical analysis of complex traits, Nat. Genet. 55 (2023), 768–776, Results (overview of ARG-Needle, Fig. 1) and Methods. <https://doi.org/10.1038/s41588-023-01379-x>
