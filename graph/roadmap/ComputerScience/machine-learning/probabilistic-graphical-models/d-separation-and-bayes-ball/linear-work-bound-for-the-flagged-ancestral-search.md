# Linear work bound for the flagged ancestral search

Let $G=(V,E)$ be a finite directed acyclic graph with disjoint query and observed sets $X,Z\subseteq V$. Store each edge once in its tail's outgoing list and once in its head's incoming list. Use a unit-cost word RAM with word-sized vertex indices and pointers, indexed flags for $X$ and $Z$, and constant-time queue operations.

First search backwards from $Z$ along incoming edges, marking each vertex when first enqueued. This gives a flag for membership in the ancestor set $A$ of $Z$, including $Z$ itself.

Next use separate visited flags for the two arrival directions at each vertex. Enqueue each state only on first marking it. Start each $x\in X$ as entered from a child. A visit to $v$ from a child scans both lists if $v\notin Z$ and neither otherwise. A visit from a parent scans the outgoing list if $v\notin Z$ and the incoming list if $v\in A$, possibly scanning both. Each incoming entry requests a visit from a child at the parent, and each outgoing entry requests a visit from a parent at the child.

Reporting each visited vertex outside $Z$ once gives exactly the vertices $y\notin Z$ for which $Z$ does not d-separate $X$ from $\{y\}$. The total time, including ancestor preprocessing, flag initialization and output, is

$$
O(\lvert V\rvert+\lvert E\rvert).
$$

## Related results

[Running time of Bayes-ball with marks](bayes-ball-running-time.md) counts work for Shachter's local marking algorithm. The [Linear step bound](../../markov-properties-and-structure-learning/bayes-ball/bayes-ball-m-time-le.md) counts specified events of a local direction search, not word-RAM operations of this search with precomputed ancestors. The edge labels in the algorithm of Geiger, Verma and Pearl are distinct from the two visited flags per vertex here.

## Depends on

- [Acyclic directed graph](../../../graph-algorithms/traversal-and-connectivity/topological-sorting/is-acyclic.md)
- [d-separation](../causal-bayesian-networks/dseparated.md)
- [Ancestors of a set of nodes](../../markov-properties-and-structure-learning/the-moralization-criterion-for-d-separation/ancestors-of.md)
- [Ball Dir](../../markov-properties-and-structure-learning/bayes-ball/ball-dir.md)
- [Directed adjacency graph](../../../graph-algorithms/traversal-and-connectivity/adjacency-list/directed-adjacency.md): here the lists have no repeated neighbors.
- [Incoming and outgoing lists for graph searches](incoming-and-outgoing-lists.md)
- [The word-RAM model](../../../../TheoryOfComputation/fine-grained-complexity/fine-grained-hypotheses/the-word-ram-model.md)

## Proof depends on

- [Reachability with precomputed collider flags](reachability-with-precomputed-collider-flags.md): the characterization of the reported vertices.

## Sources

The work bound is derived here. The following references describe related searches.

- R. D. Shachter, [*Bayes-Ball: The Rational Pastime (for Determining Irrelevance and Requisite Information in Belief Networks and Influence Diagrams)*](https://arxiv.org/pdf/1301.7412v1), UAI 1998, pp. 480–487: §§2.2 and 2.4, Theorem 1 and the credit to Geiger for active-path searches, pp. 481–482; Figure 2, p. 482 (routing); Algorithm 2 and Theorems 2 and 4, pp. 484–485 (bottom marks and running time of the local search) (not read; unverified).
- D. Geiger, T. Verma and J. Pearl, [*Identifying Independence in Bayesian Networks*](https://ftp.cs.ucla.edu/pub/stat_ser/r116-reprint.pdf), Networks 20 (1990), §3, pp. 513–514 (ordinary d-separation for disjoint sets), and §5, Algorithm 2 and Theorem 13, pp. 529–530 (ancestor flags and the separated set for a search that labels edges) (not read; unverified).
