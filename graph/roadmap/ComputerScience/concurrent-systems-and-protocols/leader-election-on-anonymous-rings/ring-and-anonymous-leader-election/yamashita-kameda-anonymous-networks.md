# Yamashita–Kameda: leader election on anonymous networks of known size

On a fixed anonymous network with port labels whose processors know the number of processors, leader election is solvable exactly when all processors have distinct views; Yamashita and Kameda extend this, via symmetricity, to edge election, spanning trees and topology recognition under four levels of knowledge.

**Theorem (Yamashita and Kameda, 1996).** Consider deterministic distributed algorithms on an *anonymous network* $(G, \lambda)$: $G$ is a finite connected undirected graph with $n \ge 1$ vertices, its vertices are processors running the same program from the same initial state, without identifiers, and $\lambda$ assigns to each processor a bijection between its incident edges and the port numbers $1, \dots, \deg(v)$; a processor sends and receives through its ports and knows the port number at which each message arrives. Processors communicate by asynchronous reliable message passing. The *view* $T(v)$ of a processor $v$ is the infinite rooted tree of all walks starting at $v$, each edge of a walk labelled by the pair of port numbers at its two ends. *Leader election* requires that in every execution exactly one processor eventually enters a leader state and every processor eventually enters a final state (leader or non-leader). Suppose every processor knows $n$. Then leader election is solvable on $(G, \lambda)$ if and only if the views of all processors are pairwise distinct; equivalently, the symmetricity $\sigma(G, \lambda)$, the common size of the classes of processors with equal views, equals $1$.

## Expansion

If two processors $u \ne v$ have equal views, then under the synchronous schedule, in which every processor takes one step per round and every message is delivered in the next round, $u$ and $v$ are in the same state after every round, by induction on rounds; so in that particular execution either both or neither become leader. This gives indistinguishable executions under a suitable schedule, not equality of local states at every time in every asynchronous execution. Conversely, if all views are distinct, by Norris's theorem views truncated at depth $n - 1$ already distinguish processors with distinct views; each processor computes its truncated view by $n - 1$ rounds of exchanging views with its neighbours, collects the truncated views of all processors (finitely many, recognizable with the knowledge of $n$), and the processor with the lexicographically smallest truncated view becomes the leader. This solves the problem on each fixed solvable network; deciding from local information whether the network is solvable, across all networks consistent with a given level of knowledge, is a different question that the source also treats.

The source more generally characterizes, in terms of symmetricity, the networks on which leader election, edge election, spanning tree construction and topology recognition are solvable under each of four levels of knowledge (none, an upper bound on $n$, $n$ itself, the topology); those characterizations are not part of this statement.

Key unstated prerequisites needed before this node is ready for formalization:

- Anonymous port-labelled networks and the asynchronous message-passing model.
- Views as infinite labelled trees, their truncations, and the equal-size property of view classes.
- Norris's theorem that views truncated at depth $n - 1$ determine views.
- Indistinguishability of processors with equal views under the synchronous schedule.

## Depends on

- [Covering maps preserve LOCAL executions; no anonymous leader election](../../local-distributed-algorithms/local-model-symmetry-and-lcl/covering-maps-preserve-local-executions-no-anonymous-leader-election.md)

## Proof depends on

- [Covering maps preserve LOCAL executions; no anonymous leader election](../../local-distributed-algorithms/local-model-symmetry-and-lcl/covering-maps-preserve-local-executions-no-anonymous-leader-election.md)

## Sources

- Masafumi Yamashita and Tsunehiko Kameda, "Computing on anonymous networks. I. Characterizing the solvable cases", IEEE Transactions on Parallel and Distributed Systems 7(1) (1996), 69–89, [https://doi.org/10.1109/71.481599](https://doi.org/10.1109/71.481599) (main results, stated in the abstract).
