# Kutten et al.: universal leader election needs Ω(m) expected messages and Ω(D) time

For randomized implicit leader election that must succeed with probability above 1 − β, every universal algorithm has, on suitable n-node graphs with Θ(m) edges, expected message cost Ω(m) for β ≤ 3/56, and on suitable graphs of diameter Θ(D) needs Ω(D) rounds; zero-message self-election succeeds only with probability about 1/e.

**Theorem (Kutten, Pandurangan, Peleg, Robinson and Trehan, 2015).** Consider synchronous distributed algorithms on connected undirected graphs in which nodes communicate by sending messages along edges in synchronous rounds, all nodes wake up simultaneously, and nodes know $n$ (and, where stated, $m$ and $D$). The model is KT0: initially a node knows its own identifier, if any, and its ports, but not the identifiers of its neighbours. *Implicit leader election* requires that exactly one node ends in the leader state; the other nodes need not learn the leader's identity. An algorithm is *universal* if it is designed to work on every graph. A randomized algorithm *solves leader election with error at most $\beta$* if on every graph it succeeds with probability at least $1 - \beta$. A success threshold is necessary: if every node independently declares itself leader with probability $1/n$, exactly one leader arises with probability $(1 - 1/n)^{n - 1} \to 1/e$, with no messages at all.

1. (Messages; Theorem 3.1.) For every $\beta \le 3/56$, all sufficiently large $n$ and every $m$ with $n \le m \le n^2$, there is a graph with $n$ nodes and $\Theta(m)$ edges on which every universal randomized algorithm solving implicit leader election with error at most $\beta$ has expected message complexity $\Omega(m)$, even if $n$ and $m$ are known to all nodes.
2. (Time; Theorem 3.13.) For a nondecreasing function $D(n)$ with $2 < D(n) < n$, and every $\beta < 1/16 - 15/(16 n^2)$, for all sufficiently large $n$ there is a graph with $n' \in \Theta(n)$ nodes and diameter $D' \in \Theta(D(n))$ on which every universal randomized algorithm solving implicit leader election with error at most $\beta$, even with distinct identifiers that may be used arbitrarily, runs for $\Omega(D')$ rounds with constant probability.
3. (Upper bound.) There is a deterministic universal leader election algorithm, using identifiers, that sends $O(m)$ messages on every graph; its running time is finite but may be very large (it is not bounded by a polynomial in $n$).

The two lower bounds are for different graph families and are not claimed simultaneously for every triple $(n, m, D)$ or on one instance.

## Expansion

Both lower bounds are indistinguishability arguments over families of graphs. For messages, one takes two copies of a dense graph and joins them by bridge edges obtained by rewiring a random pair of edges; an algorithm with expected $o(m)$ messages sends no message over the rewired edges with high probability, so its execution on the joined graph is, with large probability, the same as on two disjoint copies, in which each copy elects a leader with probability close to the success probability; the threshold $\beta \le 3/56$ makes the probability of exactly one leader in the union smaller than $1 - \beta$, a contradiction. For time, two subgraphs at distance $\Theta(D)$ cannot exchange information in $o(D)$ rounds, and the threshold on $\beta$ again forces, with constant probability, a wrong number of leaders when the algorithm stops too early. The upper bound is a separate algorithm in which candidates grow territories and messages of larger identifiers are delayed, so that every edge carries $O(1)$ messages at the cost of a large running time.

Key unstated prerequisites needed before this node is ready for formalization:

- Synchronous message passing with simultaneous wake-up and the KT0 knowledge model.
- Randomized algorithms with error at most $\beta$ and expected message complexity.
- The bridge-crossing construction joining two graph copies by rewired edges.
- Information propagation at most one hop per round and the time lower bound construction.

## Depends on

None.

## Proof depends on

None.

## Sources

- Shay Kutten, Gopal Pandurangan, David Peleg, Peter Robinson and Amitabh Trehan, "On the complexity of universal leader election", Journal of the ACM 62(1) (2015), Article 7, 1–27, [https://doi.org/10.1145/2699440](https://doi.org/10.1145/2699440) (main results, stated in the abstract).
