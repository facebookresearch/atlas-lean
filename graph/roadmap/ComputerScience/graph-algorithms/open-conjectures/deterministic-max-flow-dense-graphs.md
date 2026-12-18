# Deterministic maximum flow in nearly linear time on dense graphs

Does there exist a deterministic algorithm that computes an exact maximum $s$-$t$ flow in every directed graph with $n$ vertices, $m$ edges and polynomially bounded integer capacities in $\widetilde{O}(m + n^{1.5})$ time? Randomized algorithms achieve this bound, which is nearly linear once $m \ge n^{1.5}$.

**Problem.** The input is a directed graph $G=(V,E)$ with $n=|V| \ge 2$ and $m=|E| \ge 1$, without parallel arcs, so that $m \le n(n-1)$ and every arc and vertex fits in one $\Theta(\log n)$-bit word, distinct vertices $s,t \in V$, and capacities $u : E \to \{1, \dots, U\}$ with $U \le n^{c}$ for a fixed constant $c$. A feasible flow is $f : E \to \mathbb{R}$ with $0 \le f(e) \le u(e)$ for every arc and flow conservation at every vertex of $V \setminus \{s,t\}$; its value is the net flow out of $s$. The output is a feasible flow of maximum value, which may be taken integral.

**Model.** A word RAM with word length $\Theta(\log n)$, and deterministic algorithms only.

**Question.** For every fixed $c$, is there a deterministic algorithm and constants $C, k$ such that on every input as above it outputs a maximum flow within $C(m + n^{1.5})\log^{k} n$ steps?

## Depends on

None.

## Proof depends on

None.

## What would settle it

- A positive answer: a deterministic algorithm with a proved $(m + n^{1.5})\log^{O(1)} n$ bound, for instance from deterministic constructions of the effective-resistance estimates or sparsifiers that the randomized algorithms sample.
- A negative answer would need a superlinear lower bound for deterministic maximum flow on dense graphs, of which none is known.

## Status

As of 2026-12-12, the cited sources pose this as an open question in the versions cited; this page does not certify its present status. Van den Brand, Lee, Liu, Saranurak, Sidford, Song and Wang give a randomized $\widetilde{O}(m + n^{1.5})$-time algorithm for minimum-cost flow, and Chen, Kyng, Liu, Peng, Probst Gutenberg and Sachdeva a randomized $m^{1+o(1)}$-time algorithm ([Maximum flow in almost-linear time with a logarithmic dependence on capacities](../spanning-trees-flows-matchings/almost-linear-flows-cuts-and-dynamic-matching/almost-linear-flow-interior-point-method/almost-linear-maximum-flow.md)). Van den Brand, Chen, Kyng, Liu, Peng, Probst Gutenberg, Sachdeva and Sidford give a deterministic $m^{1+o(1)}$-time algorithm ([Deterministic minimum-cost flow in almost-linear time](../spanning-trees-flows-matchings/almost-linear-flows-cuts-and-dynamic-matching/deterministic-and-incremental-min-cost-flow/deterministic-almost-linear-min-cost-flow.md)), which settles the deterministic almost-linear question but leaves the $m^{o(1)}$ factor on dense graphs. They state that it is unclear how to obtain deterministic analogs of the randomized nearly-linear dense-graph results, and that deterministic algorithms for the accurate effective-resistance estimates or sparsifiers those results use are an open problem.

## Sources

- J. van den Brand, Y. T. Lee, Y. P. Liu, T. Saranurak, A. Sidford, Z. Song and D. Wang, "Minimum cost flows, MDPs, and $\ell_1$-regression in nearly linear time for dense instances", Proceedings of the 53rd ACM Symposium on Theory of Computing (2021); [arXiv:2101.05719v1](https://arxiv.org/abs/2101.05719v1).
- L. Chen, R. Kyng, Y. P. Liu, R. Peng, M. Probst Gutenberg and S. Sachdeva, "Maximum flow and minimum-cost flow in almost-linear time", Proceedings of the 63rd IEEE Symposium on Foundations of Computer Science (2022); [arXiv:2203.00671v2](https://arxiv.org/abs/2203.00671v2).
- J. van den Brand, L. Chen, R. Kyng, Y. P. Liu, R. Peng, M. Probst Gutenberg, S. Sachdeva and A. Sidford, "A deterministic almost-linear time algorithm for minimum-cost flow", Proceedings of the 64th IEEE Symposium on Foundations of Computer Science (2023); [arXiv:2309.16629v1](https://arxiv.org/abs/2309.16629v1), Section 1.
