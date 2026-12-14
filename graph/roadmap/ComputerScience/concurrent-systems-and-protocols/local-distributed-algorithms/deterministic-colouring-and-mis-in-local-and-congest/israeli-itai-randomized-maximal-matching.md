# Israeli–Itai randomized maximal matching in O(log n) rounds

A randomized distributed algorithm on anonymous synchronous networks computes a maximal matching in O(log n) iterations of constant length, in expectation and with high probability, because each iteration removes, in expectation, at least a constant fraction of the remaining edges.

**Theorem (Israeli and Itai, 1986).** Let $G = (V, E)$ be a finite simple graph with $n \ge 2$ vertices, run as a synchronous message-passing network in which every vertex can distinguish its incident edges (ports), has a private source of independent random bits, and needs no identifier. A *matching* is a set $M \subseteq E$ of pairwise disjoint edges; it is *maximal* if every edge of $E$ shares an endpoint with an edge of $M$. Consider the following iteration, applied to the graph $G'$ of remaining edges (initially $G' = G$, $M = \emptyset$):

1. every vertex with at least one remaining edge chooses one of its remaining edges uniformly at random;
2. every vertex that was chosen by at least one neighbour keeps one of the edges by which it was chosen, uniformly at random; the kept edges form a subgraph $H$ of maximum degree at most $2$ (a vertex is incident to at most its own chosen edge and one kept edge);
3. every vertex with at least one edge in $H$ picks one of its at most two edges of $H$ uniformly at random, and the edges picked by both endpoints are added to $M$;
4. the matched vertices and all their incident edges are deleted from $G'$.

Each iteration takes $O(1)$ communication rounds with messages of $O(1)$ bits, and $M$ is always a matching. There is an absolute constant $c \in (0, 1)$ such that, conditional on any history, the expected number of edges deleted in an iteration is at least $c\,|E(G')|$. Consequently the algorithm reaches $E(G') = \emptyset$, at which point $M$ is a maximal matching of $G$, within $O(\log n)$ iterations in expectation, and, for every constant $k$, within $O(k \log n)$ iterations with probability at least $1 - n^{-k}$.

## Expansion

Correctness is immediate: an edge enters $M$ only when both endpoints pick it in step 3, a vertex picks at most one edge, and matched vertices are removed, so $M$ stays a matching; and the algorithm stops only when no edge remains, that is, when every edge of $G$ has an endpoint matched. The constant-fraction lemma is the core of the source. A vertex is called good if a constant fraction of its neighbours have degree at most its own; at least half of the edges are incident to good vertices, and a good vertex is matched in an iteration with probability bounded below by a constant, because with constant probability it is chosen by a low-degree neighbour, keeps that edge, and both endpoints pick it in the degree-$2$ subgraph $H$. Deleting a matched vertex removes all its edges, which gives the expected decrease $c\,|E(G')|$.

The high-probability bound follows from the conditional expectation: if $m_t$ is the number of remaining edges after $t$ iterations, then $\mathbb E[m_{t+1} \mid m_t] \le (1 - c)\, m_t$, so $\mathbb E[m_t] \le (1 - c)^t n^2$, and by Markov's inequality $\Pr[m_t \ge 1] \le (1 - c)^t n^2 \le n^{-k}$ once $t \ge (k + 2) \ln n / \ln(1/(1 - c))$. The source presents the algorithm as a parallel algorithm; every step uses only communication between neighbours, which gives the distributed implementation. Luby's maximal independent set algorithm, applied to the line graph, also yields a maximal matching in $O(\log n)$ rounds, but the iteration above works directly on $G$ with constant-size messages.

Key unstated prerequisites needed before this node is ready for formalization:

- Synchronous message passing on anonymous networks with ports and private random bits.
- Matchings, maximal matchings, and the four-step iteration with its degree-at-most-2 subgraph.
- The good-vertex lemma giving an expected constant-fraction decrease of remaining edges.
- Markov's inequality applied to the expected number of remaining edges.

## Depends on

- [The LOCAL model](../../distributed-execution-models/the-local-model.md)

## Proof depends on

- [The LOCAL model](../../distributed-execution-models/the-local-model.md)
- [Luby's maximal independent set algorithm](../luby-s-maximal-independent-set-algorithm.md)

## Sources

- Amos Israeli and Alon Itai, "A fast and simple randomized parallel algorithm for maximal matching", *Information Processing Letters* 22(2), 1986, 77–80, [https://doi.org/10.1016/0020-0190(86)90144-4](https://doi.org/10.1016/0020-0190%2886%2990144-4) (the algorithm, the constant-fraction lemma and the $O(\log n)$ expected bound).
