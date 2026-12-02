# Dally–Seitz deadlock-freedom theorem

A deterministic wormhole routing function is deadlock free when its channel dependency graph is acyclic, and a cycle of channel dependencies witnessed by continuing routes can be filled into a deadlocked configuration.

**Theorem (Dally–Seitz).** Let $I = G(N, C)$ be a finite interconnection network with queue capacities $\mathrm{cap}(c) \ge 1$, $R$ a routing function on it, and $D$ its channel dependency graph, in the model and with the notion of deadlock of deadlocked configurations of wormhole networks.

1. If $D$ has no cycle, then $R$ is deadlock free.
2. If $D$ has a cycle $c_0 \to c_1 \to \dots \to c_{k-1} \to c_0$ ($k \ge 2$) such that each edge $(c_i, c_{i+1 \bmod k})$ is witnessed by a destination $n_i \neq d_i$, that is $R(c_i, n_i) = c_{i+1 \bmod k}$ with $n_i$ not the end node of $c_i$, then $R$ is not deadlock free.

The source states the result as: $R$ is deadlock free if and only if $D$ has no cycles. Clause 2 makes explicit the step in which its proof fills the cycle with flits whose routes continue along the cycle; it is automatic when, as the model intends, the routing function is consulted only for messages not yet at their destination.

**Use.** To make a routing function deadlock free it suffices to order the channels so that every route visits them in strictly decreasing order; when the physical network forces cycles, splitting physical channels into virtual channels and restricting which virtual channel a message may use breaks them.

*Boundaries.* The theorem is for deterministic routing (assumption (iii)) under wormhole flow control, and its notion of deadlock is the existence of a deadlocked legal configuration, not reachability from an empty network; formalizations working with reachable states prove a slightly different condition from which this one is derived. For adaptive routing acyclicity of the dependency graph remains sufficient by the same ordering argument but is no longer necessary. The theorem says nothing about livelock, throughput or latency.

## Depends on

- [Channel dependency graph of a routing function](channel-dependency-graph-of-a-routing-function.md)
- [Deadlocked configurations of wormhole networks](deadlocked-configurations-of-wormhole-networks.md)

## Proof depends on

- [Channel dependency graph of a routing function](channel-dependency-graph-of-a-routing-function.md)
- [Deadlocked configurations of wormhole networks](deadlocked-configurations-of-wormhole-networks.md)

## Expansion

Clause 1. (1) A finite acyclic directed graph has a topological numbering: a total order $>$ on $C$ with $c_i > c_j$ whenever $(c_i, c_j) \in E$. (2) Suppose a deadlocked configuration existed. It is nonempty, so some queue $c$ is nonempty; by the deadlock condition the queue of $R(c, \mathrm{head}(c))$ is full, so at least one queue is full. (3) Let $c_\ell$ be the least full channel in the order. Being full and $\mathrm{cap} \ge 1$, it is nonempty, so by the deadlock condition the channel $c' = R(c_\ell, \mathrm{head}(c_\ell))$ is full. (4) But $(c_\ell, c') \in E$, so $c' < c_\ell$, contradicting the minimality of $c_\ell$. Hence no deadlocked configuration exists.

Clause 2. (1) For each $i$ fill the queue of $c_i$ to capacity with flits destined for $n_i$; leave every other queue empty. The configuration is legal and nonempty. (2) For a nonempty queue $c_i$: $\mathrm{head}(c_i) = n_i \neq d_i$, and $R(c_i, n_i) = c_{i+1 \bmod k}$, whose queue is full by construction. (3) So every nonempty queue satisfies the deadlock condition, and the configuration is deadlocked. (4) A cycle has length at least 2 because $D$ has no loops.

## Sources

- W. J. Dally and C. L. Seitz, "Deadlock-free message routing in multiprocessor interconnection networks", *IEEE Transactions on Computers* C-36(5) (May 1987), 547–553, doi:[10.1109/TC.1987.1676939](https://doi.org/10.1109/TC.1987.1676939), Section II, Theorem 1 and its proof (p. 549): a cycle is filled with flits destined two channels away along the cycle; an acyclic D admits a total order with (c_i, c_j) in E implying c_i > c_j, and the least full channel's successors are not full. Section III: breaking cycles with virtual channels.
- F. Verbeek and J. Schmaltz, "Proof pearl: a formal proof of Dally and Seitz' necessary and sufficient condition for deadlock-free routing in interconnection networks", *Journal of Automated Reasoning* 48(4) (2012), 419–439, abstract: a formal proof (in ACL2) of a slightly different condition from which the original condition is derived, via an explicit waiting graph.
