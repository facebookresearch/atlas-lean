# Dally–Seitz deadlock-freedom theorem

A deterministic wormhole routing function is deadlock free exactly when its channel dependency graph, built from consecutive channels of routes, has no cycle.

**Theorem (Dally–Seitz).** Let $I = G(N, C)$ be a finite interconnection network with queue capacities $\mathrm{cap}(c) \ge 1$, $R$ a routing function on it, and $D = G(C, E)$ its channel dependency graph, whose edges join consecutive channels of routes, as defined on the channel dependency graph page. Use the route-consistent legal configurations and the notion of deadlock of deadlocked configurations of wormhole networks.

1. If $D$ has no cycle, then $R$ is deadlock free.
2. If $D$ has a cycle, then $R$ is not deadlock free.

Dally and Seitz state the result as: $R$ is deadlock free if and only if there are no cycles in $D$. The statement above reads their Definitions 3–5 with the dependency graph restricted to consecutive channels of routes and configurations restricted to route-consistent ones. Read literally, over all destinations and all configurations, clause 1 would have no instances: every channel of a finite network would have an outgoing edge, so $D$ would always contain a cycle.

**Use.** To make a routing function deadlock free it suffices to order the channels so that every route visits them in strictly decreasing order; when the physical network forces cycles, splitting physical channels into virtual channels and restricting which virtual channel a message may use breaks them, as in the four-node ring example of the channel dependency graph page.

*Boundaries.* The theorem is for deterministic routing (assumption (iii)) under wormhole flow control, and its notion of deadlock is the existence of a deadlocked legal configuration, not reachability from an empty network. It makes no claim about adaptive routing, in which a message may have several permitted next channels, and says nothing about livelock, throughput or latency.

## Depends on

- [Channel dependency graph of a routing function](channel-dependency-graph-of-a-routing-function.md)
- [Deadlocked configurations of wormhole networks](deadlocked-configurations-of-wormhole-networks.md)

## Proof depends on

- [Channel dependency graph of a routing function](channel-dependency-graph-of-a-routing-function.md)
- [Deadlocked configurations of wormhole networks](deadlocked-configurations-of-wormhole-networks.md)

## Expansion

Clause 1. (1) A finite acyclic directed graph has a topological numbering: a total order $>$ on $C$ with $c_i > c_j$ whenever $(c_i, c_j) \in E$. (2) Suppose a deadlocked configuration existed. It is nonempty, so some queue $c$ is nonempty; by the deadlock condition the queue of $R(c, \mathrm{head}(c))$ is full, so at least one queue is full. (3) Let $c_\ell$ be the least full channel in the order. Being full and $\mathrm{cap} \ge 1$, it is nonempty, so its head flit has a destination $n = \mathrm{head}(c_\ell) \neq d_\ell$, and by route consistency $c_\ell$ lies on a route to $n$ that continues after $c_\ell$; hence $c' = R(c_\ell, n)$ is the next channel on that route and $(c_\ell, c') \in E$. (4) By the deadlock condition $c'$ is full, but $c' < c_\ell$, contradicting the minimality of $c_\ell$. Hence no deadlocked configuration exists.

Clause 2. (1) Let $c_0 \to c_1 \to \dots \to c_{k-1} \to c_0$ be a cycle in $D$; $k \ge 2$ because $D$ has no loops. Each edge $(c_i, c_{i+1 \bmod k})$ comes from the route of a message to some node $n_i$ that uses $c_i$ and then $c_{i+1 \bmod k}$; so $c_i$ does not end at $n_i$, that is $n_i \neq d_i$, and $R(c_i, n_i) = c_{i+1 \bmod k}$. (2) Fill the queue of each $c_i$ to capacity with flits of one message destined for $n_i$, and leave every other queue empty. The configuration is nonempty, within capacity and route-consistent. (3) For each nonempty queue $c_i$: $\mathrm{head}(c_i) = n_i \neq d_i$, and $R(c_i, n_i) = c_{i+1 \bmod k}$, whose queue is full. (4) So the configuration is deadlocked. This is Dally and Seitz's construction, which fills the cycle "with flits destined for a node two channels away, where the first channel of the route is along the cycle".

## Sources

- W. J. Dally and C. L. Seitz, "Deadlock-free message routing in multiprocessor interconnection networks", *IEEE Transactions on Computers* C-36(5) (May 1987), 547–553, doi:[10.1109/TC.1987.1676939](https://doi.org/10.1109/TC.1987.1676939); open copy of the same text as Caltech Computer Science technical report 5231:TR:86 in the CaltechAUTHORS repository, doi:[10.7907/fd0yr-br438](https://doi.org/10.7907/fd0yr-br438), file <https://authors.library.caltech.edu/records/fd0yr-br438/files/5231-TR-86.pdf>. Section II, Theorem 1 and its proof (journal p. 549; report p. 4): a cycle is filled with flits destined two channels away along the cycle; an acyclic D admits a total order with (c_i, c_j) in E implying c_i > c_j, and the least full channel's successors are not full. Section III (journal p. 549; report pp. 4–5): breaking cycles with virtual channels.
- L. Schwiebert and D. N. Jayasimha, "A necessary and sufficient condition for deadlock-free wormhole routing", *Journal of Parallel and Distributed Computing* 32(1) (1996), 103–117, doi:[10.1006/jpdc.1996.0008](https://doi.org/10.1006/jpdc.1996.0008); open author's manuscript dated 2 July 1995 on the first author's site (page and definition numbers as there): <https://loren.eng.wayne.edu/papers/jpdc96.pdf>. Section 2 (pp. 2–3): the description of Dally and Seitz's channel dependency graph (an edge when a message is permitted to use the second channel immediately after the first) and of their result as a necessary and sufficient condition for nonadaptive routing; Section 3, Definitions 11–12 (pp. 6–7): legal configurations, in which each message occupies only channels the routing algorithm permits it to use, and deadlock configurations.
