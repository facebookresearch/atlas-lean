# Linear-time, message-optimal asynchronous MST, leader election and counting

In an asynchronous network with V nodes and E links whose nodes initially know only their own links, the Faloutsos–Molle corrected version of Awerbuch's algorithm computes a minimum spanning tree with O(E + V log V) messages in O(V) time; a leader, the node count and sensitive decomposable functions then follow by a separate reduction.

**Theorem (Awerbuch, 1987; Faloutsos and Molle, 1995 and 2004).** Let $G$ be a connected undirected network with $V \ge 2$ nodes and $E$ links, whose nodes have distinct identifiers and whose links carry distinct weights. Initially a node knows its own identifier and the weights of its incident links, attached to ports, but not the identifiers of its neighbours (the KT0 model). Communication is asynchronous: every message is delivered reliably after a finite, unpredictable delay, and messages carry $O(\log V)$ bits plus one weight or identifier. Any nonempty set of nodes wakes up spontaneously, and every other node wakes up on receiving its first message. Time is measured with every message delay normalized to at most one unit. Each node holds an input of $O(\log V)$ bits. A function $f$ of the nodes' inputs is *decomposable* if there are a fixed combining function $g$ and an encoding of partial values such that $f(A \uplus B) = g(f(A), f(B))$ for disjoint input multisets $A, B$ and every partial value $f(A)$ is encoded in $O(\log V)$ bits, so that it fits in one message (this excludes, for example, the function returning the entire sorted multiset of inputs, whose partial values grow with the number of inputs); it is *sensitive* if for every node $v$ there are two input assignments differing only at $v$ on which $f$ takes different values (examples are parity, sum and, for inputs ranging over at least two values, maximum and majority).

1. (MST) The deterministic algorithm of Faloutsos and Molle (2004), a corrected version of Awerbuch's 1987 algorithm, computes the minimum spanning tree with $O(E + V \log V)$ messages and $O(V)$ time.
2. (Reductions) Given a spanning tree known to the nodes (each node knowing its tree links), a leader can be elected, the nodes counted and a sensitive decomposable function computed, with its value output by every node, using $O(V)$ additional messages and $O(V)$ additional time; hence each of these problems is solvable with $O(E + V \log V)$ messages and $O(V)$ time.
3. (Lower bounds, separately) In this model: for every $V$ there are networks, rings with $E = V$, on which every leader election algorithm (and so every MST, counting or sensitive-function algorithm, each of which elects a leader with $O(V)$ further messages) sends $\Omega(V \log V)$ messages, for identifiers drawn from a sufficiently large range; for every $V$ and every $E$ with $V \le E \le V(V-1)/2$ up to constant factors there are networks with $\Theta(V)$ nodes and $\Theta(E)$ links on which every such algorithm sends $\Omega(E)$ messages, because in KT0 a node cannot know which ports lead to unexplored nodes; and there are networks, paths, on which every such algorithm needs $\Omega(V)$ time.

The upper bounds therefore match the message and time lower bounds, each lower bound being attained on its own worst-case family. In the KT1 model, in which nodes know their neighbours' identifiers, the $\Omega(E)$ message bound does not hold in general (King, Kutten and Thorup give $o(E)$ messages for dense graphs), so the KT0 assumption is essential. Awerbuch's originally published version can, in some executions, create cycles or exceed linear time; only the corrected protocol is claimed here.

## Expansion

The algorithm refines the Gallager–Humblet–Spira protocol, which grows fragments of the minimum spanning tree by repeatedly adding minimum-weight outgoing edges (these belong to the tree by the cut property) and merging fragments, with $O(E + V \log V)$ messages but $O(V \log V)$ time. The corrected protocol maintains the fragment invariants of that protocol: every fragment is a subtree of the unique minimum spanning tree, every fragment has a level, and a fragment of level $L$ has at least $2^L$ nodes; fragments join only along minimum-weight outgoing edges, and a fragment of lower level is absorbed into one of higher level. On top of these it controls how fragments of different sizes interact, by a counting procedure that stops a fragment's search once its size exceeds the bound allowed by its level and by restricting when a large fragment waits for a small one, so that the total time becomes linear in $V$ while the message count is unchanged; Faloutsos and Molle identified the executions in which the original control mechanism admits cycles or delays and proved the invariants and the time bound for their revision. The reductions of item 2 are standard tree computations: convergecast and broadcast along the tree elect its root as leader, count the nodes and evaluate decomposable functions: each node sends its parent one message carrying the combined $O(\log V)$-bit partial value of its subtree, the root computes the value, and a broadcast of one message per tree edge delivers it to every node, so each tree edge carries $O(1)$ messages.

Key unstated prerequisites needed before this node is ready for formalization:

- The asynchronous KT0 message-passing model with spontaneous wake-up of an arbitrary nonempty set and normalized delays.
- The cut property and the fragment invariants of the Gallager–Humblet–Spira protocol (subtrees of the MST, levels, size at least $2^L$).
- The size-counting and waiting control of the corrected protocol and its linear-time analysis.
- Decomposable and sensitive functions and their evaluation by convergecast on a tree.
- The separate lower-bound families: rings for $\Omega(V \log V)$, KT0 networks for $\Omega(E)$, paths for $\Omega(V)$ time.

## Depends on

- [Asynchronous message-passing systems](../asynchronous-message-passing-systems.md)

## Proof depends on

- [Asynchronous message-passing systems](../asynchronous-message-passing-systems.md)
- [Minimum spanning trees via graphs on the whole vertex set](../../../graph-algorithms/spanning-trees-flows-matchings/minimum-weight-outgoing-edges-and-mst-uniqueness/is-minimum-spanning-tree-iff.md)
- [With distinct weights every MOE lies in every MST](../../../graph-algorithms/spanning-trees-flows-matchings/minimum-weight-outgoing-edges-and-mst-uniqueness/moe-in-every-mst.md)
- [Invariants and progress of the Gallager–Humblet–Spira distributed MST protocol](../rings-trees-quorums-and-clocks/invariants-and-progress-of-the-gallager-humblet-spira-distributed-mst-protocol.md)

## Sources

- Michalis Faloutsos and Mart Molle, "A linear-time optimal-message distributed algorithm for minimum spanning trees", *Distributed Computing* 17(2), 2004, [https://doi.org/10.1007/s00446-004-0107-2](https://doi.org/10.1007/s00446-004-0107-2) (the corrected MST protocol, its invariants, and its message and time bounds).
- Michalis Faloutsos and Mart Molle, "Optimal distributed algorithm for minimum spanning trees revisited", *Proceedings of the Fourteenth Annual ACM Symposium on Principles of Distributed Computing (PODC '95)*, 1995, 231–237, [https://doi.org/10.1145/224964.225474](https://doi.org/10.1145/224964.225474) (the executions in which the original algorithm creates cycles or is not time-optimal).
- Baruch Awerbuch, "Optimal distributed algorithms for minimum weight spanning tree, counting, leader election, and related problems", *Proceedings of the Nineteenth Annual ACM Symposium on Theory of Computing (STOC '87)*, 1987, 230–240, [https://doi.org/10.1145/28395.28421](https://doi.org/10.1145/28395.28421) (the original algorithm, the four tasks and the lower bounds stated in the abstract).
