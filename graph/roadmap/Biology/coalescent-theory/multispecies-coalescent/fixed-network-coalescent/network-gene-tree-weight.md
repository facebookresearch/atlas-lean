# Gene-tree topology weights under independent inheritance

Fix a finite rooted binary, time-consistent network $N$ on a nonempty taxon set $X$ as in the
[lineage process](lineage-process.md). Its
[routing skeleton](../../../population-structure/admixture-graph-models/admixture-graphs/phylo-network.md)
has two children at the root, two at each internal tree node and one at each reticulation.
The leaves have one parent each and are labelled bijectively by $X$. Write $t_e \ge 0$ for the
length of edge $e$ in coalescent units. The two incoming edges of a reticulation have inheritance
probabilities $\gamma$ and $1-\gamma$, with $0 \le \gamma \le 1$; a sole incoming edge has probability $1$.

Sample one lineage per taxon at a single locus. A rooted binary gene-tree topology $g$ on $X$ is
represented by its clusters, the sets of leaf labels below its vertices. Write $p_N(g)$ for the
weight of the histories of the lineage process producing $g$, ignoring merger times, child order
and merger ranks. Use the following rules, processing children before parents:

- Start each leaf with its sampled lineage. At an internal node, collect the surviving lineages
  from all its child edges.
- At a non-root node $v$, route the $k$ lineages independently to parents. An assignment
  $a=(a_1,\ldots,a_k)$ has [weight](../../../population-structure/admixture-graph-models/admixture-graphs/route-prob-2.md)
  $\prod_{i=1}^k \gamma(v,a_i)$, where $\gamma(v,u)$ is the inheritance probability on $u\to v$.
- On each edge $e$ with $m\ge 1$ assigned lineages use the [branch step](../branch-step.md), independently
  across populations given their inputs. Draw the number $j$ of survivors at time $t_e$ and use
  the first $m-j$ mergers of an independent random-joining history of $m$ lineages. Each merger
  replaces two lineages by their union. On an empty edge make no draw and pass on no lineages.
  An edge of length zero passes its input through unchanged.
- At the root there is no further routing. Use [random joining](../../ranked-labeled-histories-of-coalescent-trees/random-joining.md)
  until only one lineage remains.

Multiply the successive choice weights along each history and sum over the histories whose
singleton and merger clusters form $g$. A history records the parent assignments and, for each
population, the sequence of unordered pairs that actually merge there. It does not order events
in different populations relative to one another. For a partial merger sequence its weight uses
the probability of that prefix, summed over all completions of the random-joining history.

## Depends on

- [Lineage process under independent inheritance](lineage-process.md)
- [Phylogenetic network (routing skeleton)](../../../population-structure/admixture-graph-models/admixture-graphs/phylo-network.md)
- [Topological order of a finite digraph](../../../../GraphTheory/directed-graphs/directed-acyclic-graphs/directed-acyclic-graphs-and-topological-orders/is-topological-order.md)
- [Routing kernel of a phylogenetic network](../../../population-structure/admixture-graph-models/admixture-graphs/route-prob-2.md)
- [Coalescence along one branch](../branch-step.md)
- [Clusters formed along a ranked history](../clades-along.md)
- [Random joining](../../ranked-labeled-histories-of-coalescent-trees/random-joining.md)

## Proof depends on

- [Exit law and merge order of the realized coalescent on one branch](../one-species-tree-branch-exit-law-and-merge-order.md)
- [The network digraph is acyclic](../../../population-structure/admixture-graph-models/admixture-graphs/is-acyclic.md)
- [Every finite acyclic digraph has a topological order](../../../../GraphTheory/directed-graphs/directed-acyclic-graphs/directed-acyclic-graphs-and-topological-orders/exists-is-topological-order.md)

## Sources

- [The routing probabilities](../../../population-structure/admixture-graph-models/admixture-graphs/route-prob-2.md), [branch step](../branch-step.md) and [random joining](../../ranked-labeled-histories-of-coalescent-trees/random-joining.md) specify the factors in the weight.
- D. Wen, Y. Yu and L. Nakhleh, *Bayesian Inference of Reticulate Phylogenies under the Multispecies Network Coalescent*, PLOS Genetics 12 (2016), e1006006, [PMC4856265.1](https://pmc.ncbi.nlm.nih.gov/articles/PMC4856265/), Materials and Methods, Definition 1 and the following MSNC subsection (network data and inheritance probabilities, here for one locus) (not read; unverified).
- V. Dinh and H. Baños, *Misspecification Strikes: ASTRAL can Mislead in the Presence of Hybridization, even for Nonanomalous Scenarios*, Molecular Biology and Evolution 42 (2025), msaf049, [PMC11934270.1](https://pmc.ncbi.nlm.nih.gov/articles/PMC11934270/), Background, The NMSC, first paragraph (independent parental origins and coalescence to a single lineage) (not read; unverified).
- Y. Yu, N. Ristic and L. Nakhleh, *Fast algorithms and heuristics for phylogenomics under ILS and hybridization*, BMC Bioinformatics 14, Suppl. 15 (2013), S6, [PMC3852049.1](https://pmc.ncbi.nlm.nih.gov/articles/PMC3852049/), Methods, equations (1) and (3), Observation 2 and Algorithms 4–5 (history weights, branch transitions, postorder traversal, splitting, merging and the infinite root branch) (not read; unverified).
