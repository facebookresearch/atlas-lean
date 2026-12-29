# Lineage process under independent inheritance

Fix a finite rooted acyclic species network $N$ with leaves labelled bijectively by a nonempty
set of taxa. Give its vertices ages that do not decrease towards the root, and each edge $e$ a
length $t_e\geq 0$ in coalescent units. A non-root vertex has either one incoming edge of
inheritance probability $1$ or two incoming edges with probabilities $\gamma$ and $1-\gamma$
for some $\gamma\in[0,1]$ at that vertex. The latter vertex is a reticulation.

At one locus, start a finite nonempty set of distinct gene copies at their sampling leaves.
The **network multispecies coalescent with independent inheritance** records the ancestry of
these copies, including the routes and the positions of mergers on the branches:

- Process children before parents. At each vertex collect the lineages arriving from its child
  edges, starting each sampled copy at its leaf as a singleton.
- At a non-root vertex each lineage independently chooses an incoming edge with the given
  probabilities. The choices are fresh at each vertex; there is no common choice for a locus.
- Run an independent Kingman coalescent on each edge given its input, for time $t_e$. Each
  unordered pair of current lineages merges at rate $1$ into the union of its two sets of copies.
  Zero or one lineage passes through unchanged, as does any input when $t_e=0$.
- At the root there is no parent choice. The root population lasts indefinitely; continue
  coalescing there until a single lineage remains.

## Depends on

- [Phylogenetic network (routing skeleton)](../../../population-structure/admixture-graph-models/admixture-graphs/phylo-network.md)
- [Routing kernel of a phylogenetic network](../../../population-structure/admixture-graph-models/admixture-graphs/route-prob-2.md)
- [Topological order of a finite digraph](../../../../GraphTheory/directed-graphs/directed-acyclic-graphs/directed-acyclic-graphs-and-topological-orders/is-topological-order.md)
- [Kingman’s partition rate matrix](../../partition-valued-kingman-coalescent/partition-rate.md)
- [Path of a continuous-time Markov chain](../../../../Probability/markov-chains/finite-continuous-time-markov-chains/finite-continuous-time-markov-chains-as-path-pro/ctmc-path.md)

## Proof depends on

- [The network digraph is acyclic](../../../population-structure/admixture-graph-models/admixture-graphs/is-acyclic.md)
- [Every finite acyclic digraph has a topological order](../../../../GraphTheory/directed-graphs/directed-acyclic-graphs/directed-acyclic-graphs-and-topological-orders/exists-is-topological-order.md)
- [Holding times and jump chain of Kingman’s coalescent](../../partition-valued-kingman-coalescent/holding-times-and-jump-chain-of-kingman-s-n-coal.md)

## Sources

- C. Meng and L. S. Kubatko, Detecting hybrid speciation in the presence of incomplete lineage sorting using gene tree incongruence: a model, *Theor. Popul. Biol.* 75 (2009), 35–45 (network coalescent).
- [Independent routing of lineages](../../../population-structure/admixture-graph-models/admixture-graphs/route-prob-2.md) and [Kingman’s pairwise rates](../../partition-valued-kingman-coalescent/partition-rate.md) specify the two local transitions.
- Y. Yu, J. H. Degnan and L. Nakhleh, *The Probability of a Gene Tree Topology within a Phylogenetic Network with Applications to Hybridization Detection*, PLOS Genetics 8 (2012), e1002660, [PMC3330115.1](https://pmc.ncbi.nlm.nih.gov/articles/PMC3330115/), Introduction, paragraph introducing binary networks, and Materials and Methods, species-network calculation, Steps 1–3 (topology mass function and [calculation using a multilabelled tree](../../../phylogenetics/inference-and-comparison/multispecies-network-coalescent-with-branch-lengths/gene-tree-topology-probability-on-a-network-via-mul-trees.md)) (not read; unverified).
