# Normalization of the network gene-tree topology weights

Let $N$ be a finite rooted binary, time-consistent network with leaves labelled bijectively by
a nonempty set $X$, nonnegative branch lengths in coalescent units and a root population of
infinite duration. At each reticulation use independent parental choices with probabilities
$\gamma,1-\gamma$ for its own $\gamma\in[0,1]$. Sample one lineage per taxon at one locus.

Let $\mathcal G_X$ be the set of rooted binary gene-tree topologies on $X$, without branch lengths,
child order or merger ranks. The [topology weights](network-gene-tree-weight.md) form a probability
mass function on this set:

$$
p_N(g)\ge 0\quad(g\in\mathcal G_X),\qquad
\sum_{g\in\mathcal G_X}p_N(g)=1.
$$

## Depends on

- [Gene-tree topology weights under independent inheritance](network-gene-tree-weight.md)

## Proof depends on

- [Merger clusters form a binary hierarchy](../../ranked-gene-trees-on-dated-species-trees/topology-is-binary-hierarchy.md)
- [Routing probabilities are nonnegative](../../../population-structure/admixture-graph-models/admixture-graphs/route-prob-nonneg-2.md)
- [Routing over parent assignments sums to one off the root](../../../population-structure/admixture-graph-models/admixture-graphs/sum-route-prob-parents-2.md)
- [Tavaré's probabilities are nonnegative](../tavare-prob-nonneg.md)
- [Tavaré's probabilities sum to one](../sum-tavare-prob.md)
- [Expectation under random joining as an average over histories](../integral-random-joining.md)

## Sources

- [The network lineage process](lineage-process.md) for the sampling model; [the binary hierarchy of merger clusters](../../ranked-gene-trees-on-dated-species-trees/topology-is-binary-hierarchy.md) for the topology convention.
- Y. Yu, J. H. Degnan and L. Nakhleh, *The Probability of a Gene Tree Topology within a Phylogenetic Network with Applications to Hybridization Detection*, PLOS Genetics 8 (2012), e1002660, [PMC3330115.1](https://pmc.ncbi.nlm.nih.gov/articles/PMC3330115/), Introduction, paragraph introducing binary networks, and Materials and Methods, species-network calculation, Step 3, text surrounding equation (3) (topology mass function and summation over histories and allele mappings) (not read; unverified).
- Y. Yu, N. Ristic and L. Nakhleh, *Fast algorithms and heuristics for phylogenomics under ILS and hybridization*, BMC Bioinformatics 14, Suppl. 15 (2013), S6, [PMC3852049.1](https://pmc.ncbi.nlm.nih.gov/articles/PMC3852049/), Methods, equations (1) and (3) and Algorithm 5 (evaluation of a topology's mass by combining branch and inheritance weights) (not read; unverified).
- D. Wen, Y. Yu and L. Nakhleh, *Bayesian Inference of Reticulate Phylogenies under the Multispecies Network Coalescent*, PLOS Genetics 12 (2016), e1006006, [PMC4856265.1](https://pmc.ncbi.nlm.nih.gov/articles/PMC4856265/), Materials and Methods, MSNC subsection, first two paragraphs (the discrete law on all topologies and the closed interval for inheritance probabilities) (not read; unverified).
