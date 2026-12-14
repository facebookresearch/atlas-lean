# Minimum spanning trees in $O(D + \sqrt{n}\,\log^* n)$ rounds of CONGEST

Kutten and Peleg compute a minimum spanning tree of an $n$-node weighted network of diameter $D$ in $O(D + \sqrt{n}\,\log^* n)$ rounds of the CONGEST model, using a fast distributed construction of small $k$-dominating sets; the bound is optimal up to polylogarithmic factors.

**Theorem (Kutten and Peleg, 1998).** Let $G = (V, E, w)$ be a connected undirected network with $n$ nodes, $m$ edges and (unweighted) diameter $D$, whose nodes have distinct identifiers and whose edge weights are distinct and polynomially bounded in $n$, each weight known to the endpoints of its edge. In the synchronous CONGEST model, where in every round each node may send a message of $O(\log n)$ bits over each incident edge, there is a distributed algorithm that computes the minimum spanning tree of $G$ (every node learns which of its incident edges belong to it) in

$$
O\bigl(D + \sqrt{n}\,\log^* n\bigr) \text{ rounds},
$$

exchanging $O(m + n^{3/2})$ messages.

## Expansion

The algorithm has two parts. The first is a controlled version of the Gallager–Humblet–Spira fragment-merging (Borůvka-type) procedure: in each phase every MST fragment finds its minimum-weight outgoing edge, which belongs to the MST by the cut property, but merging is restricted so that fragment diameters stay small. Small dominating sets on the graph of fragments are used to decide which fragments merge, and the part ends with at most $\sqrt{n}$ fragments, each of diameter $O(\sqrt{n})$.

The second part builds a breadth-first-search tree of the whole network and pipelines the inter-fragment edges up to its root. Every node forwards upward, in increasing order of weight, only those edges it has received or holds that do not close a cycle, in the graph whose vertices are the fragments, with edges it has already forwarded; this local cycle filtering is justified by the cycle property, since the heaviest edge of a cycle is not in the MST. Edges that are not in the final MST may still travel some distance, but the edges a node forwards always form a forest on the at most $\sqrt{n}$ fragments, a sparse certificate containing every MST edge among the edges that reached it, so each node forwards fewer than $\sqrt{n}$ edges. The root therefore receives at most $\sqrt{n} - 1$ edges, from which it computes the remaining MST edges, and with pipelining this takes $O(D + \sqrt{n})$ rounds, and the root broadcasts the result down the tree. The pipelining is what costs $O(n^{3/2})$ messages. The $\tilde\Omega(D + \sqrt{n})$ lower bound for MST in CONGEST shows the time bound is optimal up to polylogarithmic factors.

Key unstated prerequisites needed before this node is ready for formalization:

- The cut and cycle properties of minimum spanning trees with distinct weights.
- The analysis of controlled fragment merging: bounds on the number and diameter of fragments after each phase.
- The distributed construction of small $k$-dominating sets, with its round bound, as used to control fragment merging.
- Pipelined upcast on a breadth-first-search tree with elimination of edges by the cycle property, and its $O(D + \sqrt{n})$ round bound.

## Depends on

- [The CONGEST model of distributed computing](../../local-distributed-algorithms/deterministic-network-decomposition/the-congest-model.md)
- [Minimum spanning trees via graphs on the whole vertex set](../../../graph-algorithms/spanning-trees-flows-matchings/minimum-weight-outgoing-edges-and-mst-uniqueness/is-minimum-spanning-tree-iff.md)

## Proof depends on

- [The CONGEST model of distributed computing](../../local-distributed-algorithms/deterministic-network-decomposition/the-congest-model.md)
- [Minimum spanning trees via graphs on the whole vertex set](../../../graph-algorithms/spanning-trees-flows-matchings/minimum-weight-outgoing-edges-and-mst-uniqueness/is-minimum-spanning-tree-iff.md)
- [With distinct weights every MOE lies in every MST](../../../graph-algorithms/spanning-trees-flows-matchings/minimum-weight-outgoing-edges-and-mst-uniqueness/moe-in-every-mst.md)
- [Invariants and progress of the Gallager–Humblet–Spira distributed MST protocol](../rings-trees-quorums-and-clocks/invariants-and-progress-of-the-gallager-humblet-spira-distributed-mst-protocol.md)

## Sources

- Shay Kutten and David Peleg, "Fast Distributed Construction of Small $k$-Dominating Sets and Applications", *Journal of Algorithms* 28(1), 1998, 40–66, [https://doi.org/10.1006/jagm.1998.0929](https://doi.org/10.1006/jagm.1998.0929) (main minimum-spanning-tree result).
- Gopal Pandurangan, Peter Robinson and Michele Scquizzato, "A Time- and Message-Optimal Distributed Algorithm for Minimum Spanning Trees", *ACM Transactions on Algorithms* 16(1), 2019, 1–27, [https://doi.org/10.1145/3365005](https://doi.org/10.1145/3365005) (Section 1, which states the round and message bounds of the previous source).
- Gopal Pandurangan, Peter Robinson and Michele Scquizzato, "A Time- and Message-Optimal Distributed Algorithm for Minimum Spanning Trees", arXiv version, [https://arxiv.org/abs/1607.06883v3](https://arxiv.org/abs/1607.06883v3) (Section 1 and Table 1 for the bounds $O(D + \sqrt{n}\log^* n)$ rounds and $O(m + n^{1.5})$ messages; Sections 2.1 and 2.2 for Controlled-GHS and the Pipeline procedure as used in the previous source).
