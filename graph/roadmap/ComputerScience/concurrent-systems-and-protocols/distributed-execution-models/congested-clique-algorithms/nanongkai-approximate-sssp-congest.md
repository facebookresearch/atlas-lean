# $(1+o(1))$-approximate weighted shortest paths in $\tilde O(n^{1/2}D^{1/4} + D)$ rounds of CONGEST

In the CONGEST model, single-source shortest paths in an n-node network with polynomially bounded integer weights and hop diameter D can be (1+o(1))-approximated in Õ(n^{1/2}D^{1/4} + D) rounds with high probability, while any α-approximation of all-pairs distances needs Ω(n / log n) rounds even on diameter-2 networks with weights up to O(α).

**Theorem (Nanongkai, 2014).** Let $(G, w)$ be a weighted undirected network with $n$ nodes, identifiers in $\{1, \dots, \mathrm{poly}(n)\}$, edge weights $w : E \to \{1, 2, \dots, \mathrm{poly}(n)\}$ known to the endpoints of each edge, and hop diameter $D$ (the diameter of the underlying unweighted graph). In each synchronous round every node may send a message of $\log n$ bits over each incident edge. An $\alpha$-approximation for single-source shortest paths (SSSP) from a source $s$, whose identifier all nodes know, makes every node $v$ output $\widetilde{d}(s, v)$ with $\mathrm{dist}_{G,w}(s, v) \le \widetilde{d}(s, v) \le \alpha\, \mathrm{dist}_{G,w}(s, v)$; for all-pairs shortest paths (APSP) both $u$ and $v$ must know such an estimate of $\mathrm{dist}_{G,w}(u, v)$ for every pair. High probability means probability at least $1 - n^{-c}$ for an arbitrarily large constant $c$, and $\tilde O$ hides factors polylogarithmic in $n$.

1. (upper bound) For every constant $c > 0$ there is a randomized distributed algorithm that, on every weighted $n$-node network as above, outputs a $(1 + o(1))$-approximation of SSSP and finishes within $\tilde O(n^{1/2} D^{1/4} + D)$ rounds with probability at least $1 - n^{-c}$; the constant hidden in $\tilde O$ depends on $c$.
2. (lower bound) For every approximation factor $\alpha = \alpha(n) \ge 1$ with $\alpha \le n^{a}$ for a constant $a$, every randomized algorithm that, with probability at least $2/3$, outputs an $\alpha$-approximation of APSP on $n$-node networks with edge weights in $\{1, \dots, W\}$, where $W = \lceil 2\alpha \rceil + 1$, requires $\Omega(n / \log n)$ rounds, even when the underlying network has diameter $2$. Because the admissible weight range grows with $\alpha$, the polynomial exponent of the weight bound depends on $a$; with a weight range fixed in advance the lower bound holds only for approximation factors below that range.

## Expansion

The algorithms rest on two tools. The first is a light-weight algorithm for $h$-hop SSSP: rounding the edge weights at $O(\log n)$ scales turns $h$-hop distances into small integer distances, which a Bellman–Ford-style breadth-first exploration computes $(1+o(1))$-approximately while every node broadcasts only $O(\log n)$ times; running it from $k$ sources with random delays costs $\tilde O(k + h + D)$ rounds. The second is shortest-path diameter reduction: adding, from every node, shortcut edges to its $k$ nearest nodes, weighted by the true distances, reduces the number of hops needed by shortest paths to $O(n/k)$.

For SSSP the algorithm embeds an overlay network on a random sample of nodes that contains $s$, with virtual edges weighted by approximate bounded-hop distances, reduces its shortest-path diameter with shortcuts, solves SSSP on the overlay by communicating through $G$, and extends the overlay distances to all nodes with one more bounded-hop computation; balancing the parameters gives $\tilde O(n^{1/2}D^{1/4} + D)$. The lower bound in part 2 uses a star with centre $a$, a distinguished leaf $b$ joined to $a$ by an edge of weight $1$, and $n - 2$ further leaves $u_i$ whose edge weights $w(a, u_i) \in \{1, W\}$ encode a bit string of length $n - 2$. Then $\mathrm{dist}(b, u_i)$ is $2$ or $W + 1$, and since $\alpha \cdot 2 < W + 1$ the $\alpha$-approximate estimates known at $b$ determine every bit; all of them must reach $b$ over the single edge $\{a, b\}$, which carries $O(\log n)$ bits per round, and the two-party randomized communication complexity of transmitting $n - 2$ bits with error at most $1/3$ is $\Omega(n)$, which gives $\Omega(n / \log n)$ rounds. The diameter of the star is $2$.

Key unstated prerequisites needed before this node is ready for formalization:

- Weight rounding: the scaled $h$-hop distances approximate the true $h$-hop distances within a factor $1 + \varepsilon$.
- Random-delay scheduling of $k$ simultaneous light-weight explorations on a CONGEST network.
- The shortcut lemma reducing the shortest-path hop diameter to $O(n/k)$, and the hitting-set property of random node samples on long paths.
- The reduction of SSSP to SSSP on an overlay network of bounded hop-stretch, and the two-party message-sending lower bound used for part 3.

## Depends on

- [The CONGEST model of distributed computing](../../local-distributed-algorithms/deterministic-network-decomposition/the-congest-model.md)

## Proof depends on

- [The CONGEST model of distributed computing](../../local-distributed-algorithms/deterministic-network-decomposition/the-congest-model.md)
- [Bellman–Ford algorithm](../../../graph-algorithms/shortest-paths/bellman-ford-algorithm/bellman-ford.md)

## Sources

- Danupon Nanongkai, "Distributed approximation algorithms for weighted shortest paths", *Proceedings of the Forty-Sixth Annual ACM Symposium on Theory of Computing (STOC '14)*, 2014, 565–573, [https://doi.org/10.1145/2591796.2591850](https://doi.org/10.1145/2591796.2591850) (results stated in the abstract).
- Danupon Nanongkai, "Distributed Approximation Algorithms for Weighted Shortest Paths", arXiv version, [https://arxiv.org/abs/1403.5171v2](https://arxiv.org/abs/1403.5171v2) (Section 1.1 for the model; Definition 1.1; Theorems 1.2 and 1.3; Observation 1.4; Theorems 3.2, 3.6, 3.10 and 4.2 for the tools).
