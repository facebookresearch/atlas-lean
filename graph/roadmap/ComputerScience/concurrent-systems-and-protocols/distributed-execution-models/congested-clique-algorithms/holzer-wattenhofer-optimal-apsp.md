# Unweighted all-pairs shortest paths in $O(n)$ rounds of CONGEST

Holzer and Wattenhofer compute all-pairs shortest paths of an unweighted n-node network in O(n) rounds of the CONGEST model, and with it the diameter; by the known Ω(n / log n) lower bound for the diameter this is optimal up to a logarithmic factor.

**Theorem (Holzer and Wattenhofer, 2012).** Let $G$ be a connected undirected unweighted network with $n$ nodes and diameter $D$, whose nodes have distinct identifiers, in the synchronous message-passing model in which, in each round, every node may send a different message of $O(\log n)$ bits to each of its neighbours; nodes initially know only their identifiers and their incident edges. Then there is a deterministic distributed algorithm that computes all-pairs shortest paths, so that every node knows its hop distance to every other node, in $O(n)$ rounds; consequently the diameter of $G$ can be computed in $O(n)$ rounds. This improves the earlier $\tilde O(n)$ bounds in this unweighted setting to $O(n)$.

The source's abstract also states that shortest paths to a set $S$ of sources, with every node learning its distance to every node of $S$, can be computed in $O(|S| + D)$ rounds. That sparse-source bound does not follow from the full-tree schedule described below, whose traversal costs $\Theta(n)$ rounds even for $|S| = 1$ and $D = O(1)$; it is supplied by an independent multi-source pipelining algorithm, the source detection algorithm of Lenzen and Peleg, in which each node needs only to know whether it is a source. It is not part of this statement.

## Expansion

Distances from a single node are computed by a breadth-first search in $O(D)$ rounds. The algorithm first builds a breadth-first-search tree $T$ from a leader in $O(D)$ rounds. A token then performs a depth-first traversal of $T$, which visits every node and takes $2(n - 1)$ steps; whenever the token arrives at a node for the first time, that node waits one round and starts a breadth-first search, so that consecutive searches start at least one round apart. The analysis shows that two searches started $\delta$ rounds apart never compete for the same edge in the same direction in the same round, because the later one is at least $\delta$ hops behind the earlier along any path, so every search proceeds without delay and all $n$ searches finish within $2(n - 1) + n + D = O(n)$ rounds. The diameter is then the maximum of the eccentricities, which is aggregated over $T$ in $O(D)$ further rounds.

Key unstated prerequisites needed before this node is ready for formalization:

- Breadth-first search and breadth-first-search trees in the CONGEST model.
- Depth-first token traversal of a tree and staggered starts of searches.
- The non-collision invariant for searches started at least one round apart.
- Convergecast of eccentricities to compute the diameter.

## Depends on

- [The CONGEST model of distributed computing](../../local-distributed-algorithms/deterministic-network-decomposition/the-congest-model.md)
- [Breadth-first search](../../../graph-algorithms/traversal-and-connectivity/breadth-first-search/bfs.md)

## Proof depends on

- [The CONGEST model of distributed computing](../../local-distributed-algorithms/deterministic-network-decomposition/the-congest-model.md)
- [Breadth-first search](../../../graph-algorithms/traversal-and-connectivity/breadth-first-search/bfs.md)

## Sources

- Stephan Holzer and Roger Wattenhofer, "Optimal distributed all pairs shortest paths and applications", *Proceedings of the 2012 ACM Symposium on Principles of Distributed Computing (PODC '12)*, 2012, 355–364, [https://doi.org/10.1145/2332432.2332504](https://doi.org/10.1145/2332432.2332504) (main results, stated in the abstract).
- Christoph Lenzen and David Peleg, "Efficient distributed source detection with limited bandwidth", *Proceedings of the 2013 ACM Symposium on Principles of Distributed Computing (PODC '13)*, 2013, 375–382, [https://doi.org/10.1145/2484239.2484262](https://doi.org/10.1145/2484239.2484262) (the multi-source pipelining algorithm mentioned for the sparse-source bound).
- Aaron Bernstein and Danupon Nanongkai, "Distributed Exact Weighted All-Pairs Shortest Paths in Near-Linear Time", arXiv version, [https://arxiv.org/abs/1811.03337v2](https://arxiv.org/abs/1811.03337v2) (Section 1, which lists the previous source among the results settling the exact unweighted case with $\tilde\Theta(n)$ rounds up to polylogarithmic factors).
