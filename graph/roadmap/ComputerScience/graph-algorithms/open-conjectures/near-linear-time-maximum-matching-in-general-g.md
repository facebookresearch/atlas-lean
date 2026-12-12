# Almost-linear-time maximum matching in general graphs

Does there exist an algorithm, possibly randomized, that computes a maximum-cardinality matching of every undirected graph with $n$ vertices and $m$ edges in $(n+m)^{1+o(1)}$ time? For bipartite graphs this holds, while for general graphs the refereed bounds in the cited sources are $O(m\sqrt{n})$ and $O(n^{\omega})$.

**Problem.** The input is a simple undirected graph $G=(V,E)$ with $n=|V| \ge 1$ and $m=|E| \ge 0$, given by adjacency lists; isolated vertices are allowed. A matching is a set $M \subseteq E$ of pairwise disjoint edges, and $\nu(G)$ is the largest size of a matching. The output is a matching $M$ with $|M| = \nu(G)$.

**Model.** A word RAM with word length $\Theta(\log n)$; a randomized algorithm may read independent uniform random bits at unit cost.

**Question.** Is there an algorithm $A$ and a function $\varepsilon(N) \to 0$ as $N \to \infty$ such that on every input $A$ halts within $(n+m)^{1+\varepsilon(n+m)}$ steps on every run and outputs a maximum matching with probability at least $2/3$? A deterministic algorithm with this bound would answer the question in the strongest form.

## Depends on

None.

## Proof depends on

None.

## What would settle it

- A positive answer: an algorithm meeting the bound above with a proof of correctness and running time, for every simple graph.
- A negative answer: a proof that some family of graphs needs $(n+m)^{1+\delta}$ time for a fixed $\delta > 0$ in this model; no superlinear lower bound is known.

## Status

As of 2026-12-12, the cited sources pose this as an open question in the versions cited; this page does not certify its present status. Edmonds' blossom algorithm puts the problem in polynomial time ([General matching is in P (Edmonds' blossom algorithm)](../../../TheoryOfComputation/polynomial-time-problems/matching-in-general-graphs/matching-in-p.md)). Micali and Vazirani give an $O(m\sqrt{n})$ algorithm ([Micali-Vazirani maximum matching in O(m sqrt n) time with Vazirani's correctness proof](../../../GraphTheory/matchings-and-flows/gallai-edmonds-structure-and-blossoms/micali-vazirani-matching-algorithm.md)), and Mucha and Sankowski a randomized $O(n^{\omega})$ algorithm by Gaussian elimination, where $\omega$ is the matrix multiplication exponent. For bipartite graphs, maximum flow in almost-linear time gives an $m^{1+o(1)}$ algorithm ([Maximum bipartite matching and weighted assignment in almost-linear time](../spanning-trees-flows-matchings/almost-linear-flows-cuts-and-dynamic-matching/deterministic-and-incremental-min-cost-flow/almost-linear-bipartite-matching.md)). In 2026, Li, Li and Zhang describe general matching as untouched by these advances and claim an $n^{2+o(1)}$-time algorithm, and a manuscript released by OpenAI claims a randomized $(n+m)^{1+o(1)}$-time algorithm; both are unrefereed in the versions cited.

## Sources

- S. Micali and V. V. Vazirani, "An $O(\sqrt{|V|}\cdot|E|)$ algorithm for finding maximum matching in general graphs", Proceedings of the 21st IEEE Symposium on Foundations of Computer Science (1980) 17–27.
- M. Mucha and P. Sankowski, "Maximum matchings via Gaussian elimination", Proceedings of the 45th IEEE Symposium on Foundations of Computer Science (2004) 248–255.
- L. Chen, R. Kyng, Y. P. Liu, R. Peng, M. Probst Gutenberg and S. Sachdeva, "Maximum flow and minimum-cost flow in almost-linear time", Proceedings of the 63rd IEEE Symposium on Foundations of Computer Science (2022); [arXiv:2203.00671v2](https://arxiv.org/abs/2203.00671v2).
- G. Z. Li, J. Li and J. Zhang, "Maximum Cardinality Matching in $n^{2+o(1)}$ Time", [arXiv:2610.40591v1](https://arxiv.org/abs/2610.40591v1) (2026), unrefereed preprint.
- OpenAI, "Almost-Linear-Time Maximum-Cardinality Matching in General Graphs", manuscript (2026), unrefereed.
