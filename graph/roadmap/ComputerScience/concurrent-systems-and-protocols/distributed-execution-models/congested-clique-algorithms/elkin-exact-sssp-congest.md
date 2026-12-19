# Elkin's exact single-source shortest paths in sublinear time in CONGEST

A randomized CONGEST algorithm computes an exact shortest-paths tree from one source in a connected n-vertex graph with polynomially bounded nonnegative integer weights and hop diameter D in O((n log n)^{5/6}) rounds when D = O(√(n log n)) and O(D^{1/3}(n log n)^{2/3}) rounds otherwise, with high probability.

**Theorem (Elkin, 2020).** Let $G = (V, E, \omega)$ be a connected weighted undirected graph with $n \ge 2$ vertices, nonnegative integer edge weights $\omega(e) \in \{0, 1, \dots, n^{c_0}\}$ for a constant $c_0$, distinct vertex identifiers in $\{1, \dots, \mathrm{poly}(n)\}$, and hop diameter $D$ (the largest unweighted distance between two vertices). In the CONGEST model computation proceeds in synchronous rounds and in every round each vertex may send each neighbour a message of $O(\log n)$ bits; with the weight bound, every distance is at most $n^{c_0 + 1}$ and fits in $O(\log n)$ bits, so a message can carry $O(1)$ distances, weights or identifiers. Initially every vertex knows its identifier, the weights of its incident edges, and whether it is the designated source $r$. Then there is a randomized algorithm that, with probability at least $1 - n^{-c}$ for any constant $c$, computes an exact shortest-paths tree rooted at $r$, meaning that every vertex $v$ learns $\mathrm{dist}_{G,\omega}(r, v)$ and every $v \ne r$ learns a parent $p(v)$ with $\mathrm{dist}(r, v) = \mathrm{dist}(r, p(v)) + \omega(p(v), v)$ such that the parent pointers form a tree rooted at $r$, within

$$
O\bigl((n \log n)^{5/6}\bigr) \text{ rounds if } D = O\bigl(\sqrt{n \log n}\bigr), \qquad O\bigl(D^{1/3} (n \log n)^{2/3}\bigr) \text{ rounds otherwise.}
$$

Edges of weight $0$ are allowed, so parents are chosen by a rule that guarantees acyclicity: among the neighbours $u$ with $\mathrm{dist}(r, v) = \mathrm{dist}(r, u) + \omega(u, v)$, the parent is one minimizing the hop count of a shortest path from $r$, ties broken by identifier. The source also gives an exact all-pairs algorithm, which is slower than the later $\tilde O(n)$-round exact all-pairs algorithm under the same assumptions and is not part of this statement; what is new here is the single-source tree in sublinear time.

## Expansion

The algorithm samples a set $V'$ of skeleton vertices, each vertex independently with a probability $q$, together with $r$. Fix for every pair of vertices a *canonical* shortest path: among the shortest paths, one with the fewest edges, ties broken lexicographically by the sequence of identifiers. With high probability every canonical shortest path with at least $C \log n / q$ edges contains a sampled vertex among every $C \log n / q$ consecutive vertices, by a union bound over the at most $n^2$ canonical paths and their segments; such a statement cannot be made for all shortest paths, of which there may be exponentially many (for example in a layered graph of zero-weight edges). Consider the skeleton graph $G'$ on $V'$ whose edges carry the distances realized by paths of at most $C \log n / q$ hops in $G$. The algorithm builds an exact hopset $G''$ for $G'$ (a set of shortcut edges, weighted by true distances, after whose addition every skeleton distance is realized by a path of $O(N/k)$ hops, where $N = |V'|$ and $k$ is a parameter) without computing $G'$ itself. It then runs a Bellman–Ford exploration on $G' \cup G''$ for that many iterations: in each iteration the skeleton vertices upcast their distance estimates through a breadth-first-search tree of $G$ and the estimates are broadcast by pipelining, after which a Bellman–Ford exploration in $G$ of depth $O(\log n / q)$ computes the needed edges of $G'$ on the fly and extends the estimates to all vertices, tracking hop counts to choose acyclic parents. Choosing $q$ and $k$ to balance the sampling, hopset and exploration costs gives the two bounds.

Key unstated prerequisites needed before this node is ready for formalization:

- The CONGEST model with polynomially bounded integer weights, so that distances fit in $O(\log n)$-bit words.
- Canonical (minimum-hop, lexicographically least) shortest paths and the skeleton hitting lemma by a union bound.
- Exact hopsets for the skeleton graph and their construction without materializing it.
- Pipelined broadcast on a breadth-first-search tree and bounded-depth Bellman–Ford with hop counts.

## Depends on

- [The CONGEST model of distributed computing](../../local-distributed-algorithms/deterministic-network-decomposition/the-congest-model.md)

## Proof depends on

- [The CONGEST model of distributed computing](../../local-distributed-algorithms/deterministic-network-decomposition/the-congest-model.md)
- [Bellman–Ford algorithm](../../../graph-algorithms/shortest-paths/bellman-ford-algorithm/bellman-ford.md)

## Sources

- Michael Elkin, "Distributed Exact Shortest Paths in Sublinear Time", *Journal of the ACM* 67(3), 2020, 1–36, [https://doi.org/10.1145/3387161](https://doi.org/10.1145/3387161) (results stated in the abstract).
- Michael Elkin, "Distributed Exact Shortest Paths in Sublinear Time", arXiv version, [https://arxiv.org/abs/1703.01939v3](https://arxiv.org/abs/1703.01939v3) (Section 1.1 for the model; Theorem 2.1 for the hopset; Theorem 3.4 and Theorem 4.2 for the single-source bounds; abstract for the all-pairs bound).
