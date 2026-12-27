# Linear-time d-separation with precomputed ancestors

Let $G = (V, E)$ be a finite DAG, $X \subseteq V$ a query set and $Z \subseteq V$ a conditioning set
with $X \cap Z = \emptyset$. A trail is active given $Z$ if every collider on it is in $Z$ or has a
descendant in $Z$ and every non-collider on it is outside $Z$. Search over states $(v, \mathrm{dir})$,
where $\mathrm{dir}$ records whether $v$ was entered from a child or from a parent, with the standard
passing rules (a non-collider passes the search only if it is not in $Z$; a collider passes it only if it
is an ancestor of $Z$ or in $Z$), returns exactly the set of $y \notin Z$ such that some active trail
joins $X$ and $y$, that is, such that $X$ and $\{y\}$ are not d-separated by $Z$. With adjacency lists and
the ancestors of $Z$ precomputed, it runs in $O(\lvert V \rvert + \lvert E \rvert)$ time on a random-access
machine with unit-cost operations.

## Expansion

The remaining step is to settle correctness and the unit-cost time bound for the version that
precomputes ancestors rather than checking for observed descendants by local visits.

## Related results

For Shachter's local search, see the following pages. The case with no designated deterministic
nodes and endpoints outside $Z$ uses ordinary d-separation.

- [Functional determination in a belief network](functional-determination.md)
- [D-separation in a structured belief network](structured-d-separation.md)
- [Bayes-ball with top and bottom marks](bayes-ball-marking.md)
- [Bayes-ball identifies the D-separated nodes](bayes-ball-irrelevance.md)
- [Running time of Bayes-ball with marks](bayes-ball-running-time.md)

For the version that records visits by direction, see
[Bayes-ball decides d-separation from a node](../../markov-properties-and-structure-learning/bayes-ball/mem-bayes-ball-relevant-iff.md)
and [Linear step bound](../../markov-properties-and-structure-learning/bayes-ball/bayes-ball-m-time-le.md).

## Depends on

- [Acyclic directed graph](../../../graph-algorithms/traversal-and-connectivity/topological-sorting/is-acyclic.md)
- [Parents of a vertex in a finite digraph](../../../../GraphTheory/directed-graphs/directed-acyclic-graphs/directed-acyclic-graphs-and-topological-orders/parents-of.md)
- [Bayesian network](../bayesian-networks/bayes-net.md)
- [Edge of a Bayesian network](../causal-bayesian-networks/edge.md)
- [Adjacency in the skeleton of a Bayesian network](../causal-bayesian-networks/adj.md)
- [Path in the skeleton of a Bayesian network](../causal-bayesian-networks/is-path.md)
- [Descendant relation in a Bayesian network](../causal-bayesian-networks/is-descendant.md)
- [Blocking at a node of a path](../causal-bayesian-networks/blocked-at.md)
- [Blocked path](../causal-bayesian-networks/path-blocked.md)
- [d-separation](../causal-bayesian-networks/dseparated.md)
- [Ancestors of a set of nodes](../../markov-properties-and-structure-learning/the-moralization-criterion-for-d-separation/ancestors-of.md)
- [Directed adjacency graph](../../../graph-algorithms/traversal-and-connectivity/adjacency-list/directed-adjacency.md)
- [Ball Dir](../../markov-properties-and-structure-learning/bayes-ball/ball-dir.md)
- [Incoming and outgoing lists for graph searches](incoming-and-outgoing-lists.md)
- [The word-RAM model](../../../../TheoryOfComputation/fine-grained-complexity/fine-grained-hypotheses/the-word-ram-model.md)

## Sources

- R. D. Shachter, [*Bayes-Ball: The Rational Pastime (for Determining Irrelevance and Requisite Information in Belief Networks and Influence Diagrams)*](https://arxiv.org/pdf/1301.7412v1), UAI 1998, pp. 480–487: §§2.2 and 2.4, Theorem 1 and the credit to Geiger for active-path searches, pp. 481–482; Figure 2, p. 482 (routing); Algorithm 2 and Theorems 2 and 4, pp. 484–485 (bottom marks and running time of the local search).
- D. Geiger, T. Verma and J. Pearl, [*Identifying Independence in Bayesian Networks*](https://ftp.cs.ucla.edu/pub/stat_ser/r116-reprint.pdf), Networks 20 (1990), §3, pp. 513–514 (ordinary d-separation for disjoint sets), and §5, Algorithm 2 and Theorem 13, pp. 529–530 (ancestor flags and the separated set for a search that labels edges).
