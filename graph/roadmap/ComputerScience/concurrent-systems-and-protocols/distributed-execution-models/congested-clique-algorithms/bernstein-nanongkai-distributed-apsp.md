# Exact weighted all-pairs shortest paths in $\tilde O(n)$ rounds of CONGEST

Bernstein and Nanongkai give a randomized Las Vegas algorithm that computes exact all-pairs shortest-path distances in an n-node network with polynomially bounded nonnegative integer weights in Õ(n) rounds of the CONGEST model with high probability, matching the known Ω̃(n) lower bound up to polylogarithmic factors.

**Theorem (Bernstein and Nanongkai, 2019).** Let the communication network be a connected undirected $n$-node graph $G$ whose nodes have unique identifiers and unbounded local computation, each node initially knowing the identifiers of its neighbours and the weights of its incident edges, with integer weights $w : E \to \{0, 1, \dots, n^{c_0}\}$ for a constant $c_0$, so that every distance fits in $O(\log n)$ bits. In each synchronous round every node may send a message of $O(\log n)$ bits to each neighbour (the CONGEST model). In the all-pairs shortest paths problem every node $v$ must learn $\mathrm{dist}(u, v)$ for every node $u$. There is a randomized Las Vegas algorithm that always outputs the correct distances and, for every constant $c$, terminates within $\tilde O(n)$ rounds with probability at least $1 - n^{-c}$ (the constant in $\tilde O$ depending on $c$), where $\tilde O$ hides factors polylogarithmic in $n$. The source also extends the algorithm to directed graphs and to the broadcast CONGEST model, in which a node sends the same message to all its neighbours in a round; those extensions, and the treatment of negative weights, are not part of this statement.

## Expansion

Fix for every ordered pair of nodes a *canonical* shortest path: among the shortest paths, one with the fewest edges, ties broken lexicographically by identifiers. The algorithm samples a hierarchy $V = S_0 \supseteq S_1 \supseteq \dots \supseteq S_{\log n + 1} = \emptyset$, putting each node in $S_i$ independently with probability $2^{-i}$, so that with high probability $|S_i| = \tilde O(n / 2^i)$ and, by a union bound over the at most $n^2$ canonical paths, every canonical shortest path with at least $C 2^i \log n$ nodes contains a node of $S_i$; no such statement is made for all of the possibly exponentially many shortest paths. It proceeds in phases from $i = \log n$ down to $0$, maintaining that at the end of phase $i$ every node knows its exact distances from all nodes of $S_i$. A phase combines bounded-hop Bellman–Ford explorations from the nodes of $S_i$, scheduled together with random delays, with a primitive based on random filtered broadcasting, which lets every node $v$ learn $\min_{b \in B} \mathrm{dist}(a, b) + \mathrm{dist}(b, v)$ for all $a \in A$ in $\tilde O(n)$ rounds when nodes of $B$ know their distances from $A$; each phase costs $\tilde O(n)$ rounds with high probability.

Correctness is first shown with high probability and is made unconditional by a verify-and-restart test in $O(n)$ rounds. Each node $v$ holds, for every $u$, an estimate $d(u, v)$ and a hop count $h(u, v)$, and sends both to its neighbours. The test checks (local inequalities) $d(u, v) \le d(u, x) + w(x, v)$ for every neighbour $x$, and $d(u, u) = 0$; and (path witnesses) for $v \ne u$, some neighbour $x$ satisfies $d(u, v) = d(u, x) + w(x, v)$ and $h(u, v) = h(u, x) + 1$. The inequalities alone do not suffice: the all-zero estimate $d \equiv 0$ satisfies them on every graph with positive weights. The witnesses with strictly decreasing hop counts show that every estimate is the length of an actual path, so $d \ge \mathrm{dist}$, and the inequalities with $d(u, u) = 0$ give $d \le \mathrm{dist}$ by induction along a shortest path. If any node detects a violation, the result is broadcast and the algorithm restarts with fresh randomness; the expected number of restarts is $O(1)$, and the round bound holds with high probability.

Key unstated prerequisites needed before this node is ready for formalization:

- The CONGEST model with polynomially bounded integer weights and $O(\log n)$-bit distances.
- Canonical shortest paths and the hierarchical sampling hitting lemma by a union bound.
- Bounded-hop Bellman–Ford with random-delay scheduling, and random filtered broadcasting.
- The verify-and-restart test combining local inequalities with hop-ranked path witnesses.

## Depends on

- [The CONGEST model of distributed computing](../../local-distributed-algorithms/deterministic-network-decomposition/the-congest-model.md)

## Proof depends on

- [The CONGEST model of distributed computing](../../local-distributed-algorithms/deterministic-network-decomposition/the-congest-model.md)
- [Bellman–Ford algorithm](../../../graph-algorithms/shortest-paths/bellman-ford-algorithm/bellman-ford.md)

## Sources

- Aaron Bernstein and Danupon Nanongkai, "Distributed exact weighted all-pairs shortest paths in near-linear time", *Proceedings of the 51st Annual ACM SIGACT Symposium on Theory of Computing (STOC '19)*, 2019, 334–342, [https://doi.org/10.1145/3313276.3316326](https://doi.org/10.1145/3313276.3316326) (results stated in the abstract).
- Aaron Bernstein and Danupon Nanongkai, "Distributed Exact Weighted All-Pairs Shortest Paths in Near-Linear Time", arXiv version, [https://arxiv.org/abs/1811.03337v2](https://arxiv.org/abs/1811.03337v2) (Section 1, paragraph "Our result" and the Remark on Las Vegas correctness; Section 2 for the overview; Section 3.1 for the model and the remark on edge weights and directions; Appendix B for negative weights).
