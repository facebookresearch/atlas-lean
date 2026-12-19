# Kuhn–Lynch–Oshman: counting and token dissemination in T-interval connected dynamic networks

In synchronous dynamic networks whose edges are chosen by an adversary every round, nodes with unique identifiers can count the network and disseminate all tokens in $O(n^2)$ rounds if every round's graph is connected, and in $O(n + n^2/T)$ rounds under known $T$-interval connectivity, while token-forwarding needs $\Omega(n \log k)$ rounds.

**Theorem (Kuhn, Lynch and Oshman, 2010).** A *dynamic graph* is a pair $G = (V, E)$ where $V$ is a fixed set of $n$ nodes with unique identifiers from a namespace $U$, and $E$ maps each round $r \in \mathbb{N}$ to a set $E(r)$ of undirected edges on $V$. It is *$T$-interval connected*, for $T \ge 1$, if for every $r$ the static graph $\big(V, \bigcap_{i=r}^{r+T-1} E(i)\big)$ is connected. Nodes run in synchronous rounds and start together; in each round the adversary chooses $E(r)$, seeing the nodes' states at the start of the round, while each node, not knowing its current neighbours, broadcasts one message, which is delivered to all its neighbours in $E(r)$. Nodes initially know nothing about the network. *Counting* requires every node to terminate and output $n$. In *$k$-token dissemination* each node starts with a set of tokens, $k$ distinct tokens in total, each of $O(\log n)$ bits, and every node must terminate and output all $k$ tokens; lower bounds refer to the worst case over initial token placements (with an initial placement in which every node already knows every token there is nothing to do) and concern $n \ge 2$ and $1 \le k \le n$; *all-to-all token dissemination* is the case $k = n$ with one token per node, where nodes do not know $n$.

1. In $1$-interval connected dynamic graphs, counting and all-to-all token dissemination can be solved deterministically in $O(n^2)$ rounds.
2. In $T$-interval connected dynamic graphs, when $T$ is known to the nodes, counting and all-to-all token dissemination can be solved deterministically in $O(n + n^2/T)$ rounds.
3. Call an algorithm *token-forwarding* if it does not combine or alter tokens but only stores them and broadcasts one of them per round. Consider deterministic centralized token-forwarding algorithms, in which a central authority that sees the state and history of the whole network, but not the edges of the current round, tells each node which token to broadcast. Since such an algorithm is deterministic, the adversary can compute the tokens chosen for round $r$ before setting $E(r)$. For all $n \ge 2$ and $2 \le k \le n$ there are an initial placement of $k$ tokens and an adversary, keeping every round's graph connected, against which every such algorithm requires $\Omega(n \log k)$ rounds.
4. Call a token-forwarding algorithm *knowledge-based* if each node's choice of token depends only on its own random choices and on the sets of tokens it knew in each round up to the current one. For all $n \ge 2$, $1 \le k \le n$ and $1 \le T$, there are an initial placement and an adversary, which chooses the edges of round $r$ after the nodes have chosen the tokens they broadcast in round $r$ and keeps the graph $T$-interval connected, such that every knowledge-based algorithm, deterministic or randomized, that completes $k$-token dissemination by round $R$ with probability at least $1/2$ has $R = \Omega(n + nk/T)$.

The algorithms of parts 1 and 2 use messages of $O(\log n + d)$ bits, where $d$ is the size of a node's input.

## Expansion

The basic fact is that in a $1$-interval connected graph the set of nodes causally influenced by a given node grows by at least one node per round, because every cut is crossed by an edge in every round; hence $n - 1$ rounds suffice for information to spread from one node to all. The algorithms first solve *$k$-committee election*, partitioning the nodes into committees of at most $k$ nodes, with a single committee when $k \ge n$: a leader repeatedly polls for the smallest identifier not yet in its committee and invites it, each phase lasting $k - 1$ rounds, which gives $O(k^2)$ rounds; a *$k$-verification* protocol then lets the nodes check whether $n \le k$, and doubling $k$ yields counting in $O(n^2)$ rounds, with tokens attached to the invitations for dissemination. Under $T$-interval connectivity, a pipelining procedure exchanges $T$ pieces of information through the stable subgraph within $O(n)$ rounds, so that committees grow by $T$ nodes per cycle, giving $O(k + k^2/T)$ rounds for committee election and $O(n + n^2/T)$ overall. The $\Omega(n \log k)$ bound is a potential argument: the adversary builds each round's graph so that, after adding all free edges across which neither endpoint learns anything, the potential $\Phi(r) = \sum_{u \in V} \sum_{i=0}^{|A_u(r)| - 1} 1/(k - i)$, where $A_u(r)$ is the set of tokens $u$ knows in round $r$, increases by only a constant per round, while it must reach $n H_k = \Theta(n \log k)$ when all nodes know all tokens.

Key unstated prerequisites needed before this node is ready for formalization:

- The dynamic graph model with an adaptive adversary choosing each round's edges, broadcast communication, and unique identifiers.
- Lamport's causal order on (node, round) pairs and the lemma that in $1$-interval connected graphs the set of nodes that have heard from a given node grows by at least one per round until it is $V$.
- The $k$-committee election and $k$-verification protocols and their correctness in $1$-interval and $T$-interval connected graphs.
- The potential function and adversary construction for part 3, and the definition of knowledge-based algorithms for part 4.

## Depends on

None.

## Proof depends on

- [An edge leaves every nonempty proper vertex set of a preconnected graph](../../../../GraphTheory/paths-cycles-connectivity/reachability-and-connectedness/exists-adj-of-mem-of-not-mem.md)

## Sources

- Fabian Kuhn, Nancy Lynch and Rotem Oshman, "Distributed computation in dynamic networks", Proceedings of the 42nd ACM Symposium on Theory of Computing (STOC 2010), ACM (2010), 513–522, [https://doi.org/10.1145/1806689.1806760](https://doi.org/10.1145/1806689.1806760) (Definition 2.1 and problem definitions in Section 2; Corollary 5.2 for part 1; Theorem 6.3 for part 2; Theorem 8.1 for part 3; Theorem 8.2 for part 4).
