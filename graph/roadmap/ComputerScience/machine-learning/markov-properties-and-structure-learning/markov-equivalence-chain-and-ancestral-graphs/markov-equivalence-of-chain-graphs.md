# Markov equivalence of chain graphs: same skeleton and same complexes

Two chain graphs are Markov equivalent under the LWF reading exactly when they share their skeleton and their complexes, and each equivalence class has a unique largest chain graph.

**Theorem (Markov equivalence of chain graphs).** For a chain graph $G$, a *complex* is an induced subgraph of the form $a\to c_1-c_2-\dots-c_k\leftarrow b$ with $k\ge1$ and $a,b$ non-adjacent. Two chain graphs $G_1,G_2$ on the same finite vertex set induce the same LWF global Markov independence model if and only if they have the same skeleton and the same complexes. Each Markov equivalence class of chain graphs has a unique element with the largest number of undirected edges, its largest chain graph, which reduces to the essential graph when the class contains a DAG.

## Expansion

The skeleton is recovered because adjacent vertices are never separated, and complexes are recovered from separation statements in moralized anterior graphs, just as v-structures are for DAGs. Conversely, graphs with the same skeleton and complexes have the same moralized anterior graphs for all sets. The largest chain graph is obtained by merging chain components without creating new complexes. A good expansion adds pages for complexes, the skeleton lemma and the union of equivalent chain graphs.

## Depends on

- [Verma–Pearl characterization of Markov equivalence for Bayesian networks](../verma-and-pearl-same-d-separations-give-the-same/markov-equivalent-iff-d-separated-iff.md)
- [V-structure in a directed graph](../../probabilistic-graphical-models/markov-equivalence-and-bayesian-network-scores/is-vstructure.md)

## Proof depends on

- [Verma–Pearl characterization of Markov equivalence for Bayesian networks](../verma-and-pearl-same-d-separations-give-the-same/markov-equivalent-iff-d-separated-iff.md)
- [V-structure in a directed graph](../../probabilistic-graphical-models/markov-equivalence-and-bayesian-network-scores/is-vstructure.md)
- [Equivalence of the LWF chain graph Markov properties](equivalence-of-lwf-chain-graph-markov-properties.md)

## Sources

- S. A. Andersson, D. Madigan, M. D. Perlman, *On the Markov equivalence of chain graphs, undirected graphs, and acyclic digraphs*, Scandinavian Journal of Statistics 24(1):81-102, 1997. Sections 2-3 (Frydenberg's theorem and the largest chain graph). <https://doi.org/10.1111/1467-9469.00050>
- S. L. Lauritzen, *Graphical Models*, Oxford Statistical Science Series 17, Clarendon Press, Oxford, 1996. Section 3.2.3. <https://doi.org/10.1093/oso/9780198522195.001.0001>
