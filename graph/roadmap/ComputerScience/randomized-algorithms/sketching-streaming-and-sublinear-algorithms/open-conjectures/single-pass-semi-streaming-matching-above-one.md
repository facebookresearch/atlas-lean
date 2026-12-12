# Beating one half for single-pass semi-streaming maximum matching

Does there exist a single-pass semi-streaming algorithm that approximates the maximum matching of a graph given as an adversarially ordered edge stream within a factor $\alpha > 1/2$? The greedy algorithm achieves $1/2$, and a 2026 preprint claims that no algorithm does better.

**Model.** An insertion-only graph stream lists every edge of a simple undirected graph $G=(V,E)$ with $|V| = n$ exactly once, in an order chosen by an adversary, as in [Semi-streaming graph model with insertion-only, dynamic and random-order edge streams](../semi-streaming-matching-and-vertex-cover/semi-streaming-graph-model.md). A single-pass semi-streaming algorithm reads the stream once, uses $O(n\log^{c} n)$ bits of memory for a constant $c$, and at the end outputs a matching $M \subseteq E$. With $\mu(G)$ the maximum size of a matching, the algorithm $\alpha$-approximates maximum matching if $|M| \ge \alpha\,\mu(G)$ for every $G$ and every order, with probability at least $2/3$ for randomized algorithms ([Approximate maximum matching and vertex cover in a graph stream](../semi-streaming-matching-and-vertex-cover/approximate-matching-in-graph-streams.md)).

**Question.** Is there a constant $\alpha > 1/2$ and a single-pass semi-streaming algorithm, deterministic or randomized, that $\alpha$-approximates maximum matching on every adversarially ordered insertion-only stream? The question is open even for bipartite graphs.

## Depends on

- [Semi-streaming graph model with insertion-only, dynamic and random-order edge streams](../semi-streaming-matching-and-vertex-cover/semi-streaming-graph-model.md)
- [Approximate maximum matching and vertex cover in a graph stream](../semi-streaming-matching-and-vertex-cover/approximate-matching-in-graph-streams.md)

## Proof depends on

None.

## What would settle it

- A positive answer: an algorithm with a proof that it outputs a matching of size at least $\alpha\,\mu(G)$ for a fixed $\alpha > 1/2$ within $O(n\log^{O(1)} n)$ bits.
- A negative answer: a proof that for every $\alpha > 1/2$ every single-pass algorithm achieving ratio $\alpha$ needs $n^{1+\Omega(1)}$ bits of memory, which would make the greedy maximal matching optimal.

## Status

As of 2026-12-12, the cited sources pose this as an open question in the versions cited; this page does not certify its present status. Feigenbaum, Kannan, McGregor, Suri and Zhang introduced the semi-streaming model, where the greedy maximal matching gives ratio $1/2$. Kapralov shows that ratio $1 - 1/e$ is impossible in a single pass under vertex arrivals ([No single-pass semi-streaming algorithm beats 1 - 1/e for bipartite matching under vertex arrivals](../semi-streaming-matching-and-vertex-cover/one-minus-inverse-e-barrier-for-streaming-matching.md)), and later that ratio $1/(1 + \ln 2) \approx 0.59$ is impossible under edge arrivals. In random-order streams ratios above $1/2$ are achievable ([Bernstein's (2/3 - eps)-approximate matching in random-order semi-streams](../semi-streaming-matching-and-vertex-cover/random-order-streaming-two-thirds-matching.md)). A 2026 preprint by Assadi, Jiang and Xiang claims that no single-pass semi-streaming algorithm beats $1/2$, which would answer the question negatively; it is unrefereed in the version cited.

## Sources

- J. Feigenbaum, S. Kannan, A. McGregor, S. Suri and J. Zhang, "On graph problems in a semi-streaming model", Theoretical Computer Science 348(2–3) (2005) 207–216, [doi:10.1016/j.tcs.2005.09.013](https://doi.org/10.1016/j.tcs.2005.09.013).
- M. Kapralov, "Better bounds for matchings in the streaming model", Proceedings of the 24th ACM-SIAM Symposium on Discrete Algorithms (2013); [arXiv:1206.2269v1](https://arxiv.org/abs/1206.2269v1).
- M. Kapralov, "Space lower bounds for approximating maximum matching in the edge arrival model", Proceedings of the 32nd ACM-SIAM Symposium on Discrete Algorithms (2021); [arXiv:2103.11669v1](https://arxiv.org/abs/2103.11669v1).
- S. Assadi, M. Jiang and M. Xiang, "Semi-Streaming Matching in a Single Pass II: Greedy is Optimal", [arXiv:2607.14656v2](https://arxiv.org/abs/2607.14656v2) (2026), unrefereed preprint.
