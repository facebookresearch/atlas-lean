# Reachability with precomputed collider flags

Let $G=(V,E)$ be a finite directed acyclic graph, with disjoint query and observed sets $X,Z\subseteq V$. Write $A$ for the ancestors of $Z$, including $Z$ itself. Thus $v\in A$ if a directed path of zero or more edges leads from $v$ to a vertex of $Z$.

A trail here is a path of distinct vertices in the skeleton of $G$. An interior vertex is a collider if both incident path edges point into it. The path is active given $Z$ if each collider lies in $A$ and every other interior vertex lies outside $Z$. We consider only endpoints outside $Z$.

Use two states per vertex, recording arrival from a child or from a parent. Start at each $x\in X$ as if arriving from a child, even when $x$ has no children. At $v$, use these rules:

- From a child, send to every parent and child if $v\notin Z$, and nowhere otherwise.
- From a parent, send to every child if $v\notin Z$ and to every parent if $v\in A$. Apply both tests independently.

Sending to a parent gives an arrival from a child there. Sending to a child gives an arrival from a parent there. Report a vertex if it lies outside $Z$ and at least one of its states is reachable. An observed collider can pass a visit without being reported.

The reported vertices are exactly the $y\notin Z$ joined to some $x\in X$ by an active path, equivalently those for which $Z$ does not d-separate $X$ from $\{y\}$. The path of length zero reports each vertex of $X$. If $X$ is empty, the reported set is empty.

## Related results

This search uses ordinary d-separation, with no designated deterministic nodes. In a structured belief network, [D-separation](structured-d-separation.md) also accounts for [functional determination](functional-determination.md). Shachter's [Bayes-ball with top and bottom marks](bayes-ball-marking.md) [identifies the D-separated nodes](bayes-ball-irrelevance.md).

The local direction search in [Bayes-ball decides d-separation from a node](../../markov-properties-and-structure-learning/bayes-ball/mem-bayes-ball-relevant-iff.md) does not precompute $A$. Geiger, Verma and Pearl use ancestor flags but label edges rather than vertex-direction pairs.

## Depends on

- [Acyclic directed graph](../../../graph-algorithms/traversal-and-connectivity/topological-sorting/is-acyclic.md)
- [Parents of a vertex in a finite digraph](../../../../GraphTheory/directed-graphs/directed-acyclic-graphs/directed-acyclic-graphs-and-topological-orders/parents-of.md)
- [Bayesian network](../bayesian-networks/bayes-net.md): only the directed graph is used.
- [Edge of a Bayesian network](../causal-bayesian-networks/edge.md)
- [Adjacency in the skeleton of a Bayesian network](../causal-bayesian-networks/adj.md)
- [Path in the skeleton of a Bayesian network](../causal-bayesian-networks/is-path.md)
- [Descendant relation in a Bayesian network](../causal-bayesian-networks/is-descendant.md)
- [Blocking at a node of a path](../causal-bayesian-networks/blocked-at.md)
- [Blocked path](../causal-bayesian-networks/path-blocked.md)
- [d-separation](../causal-bayesian-networks/dseparated.md)
- [Ancestors of a set of nodes](../../markov-properties-and-structure-learning/the-moralization-criterion-for-d-separation/ancestors-of.md)
- [Ball Dir](../../markov-properties-and-structure-learning/bayes-ball/ball-dir.md)

## Sources

The reachability statement is derived here. The following references describe related searches.

- R. D. Shachter, [*Bayes-Ball: The Rational Pastime (for Determining Irrelevance and Requisite Information in Belief Networks and Influence Diagrams)*](https://arxiv.org/pdf/1301.7412v1), UAI 1998, pp. 480–487: §§2.2 and 2.4, Theorem 1 and the credit to Geiger for active-path searches, pp. 481–482; Figure 2, p. 482 (routing); Algorithm 2 and Theorems 2 and 4, pp. 484–485 (bottom marks and running time of the local search) (not read; unverified).
- D. Geiger, T. Verma and J. Pearl, [*Identifying Independence in Bayesian Networks*](https://ftp.cs.ucla.edu/pub/stat_ser/r116-reprint.pdf), Networks 20 (1990), §3, pp. 513–514 (ordinary d-separation for disjoint sets), and §5, Algorithm 2 and Theorem 13, pp. 529–530 (ancestor flags and the separated set for a search that labels edges) (not read; unverified).
