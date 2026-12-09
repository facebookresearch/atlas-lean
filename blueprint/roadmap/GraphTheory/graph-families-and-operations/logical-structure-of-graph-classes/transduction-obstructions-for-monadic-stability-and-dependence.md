# Transduction obstructions for monadic stability and dependence

Let $\mathcal C$ be any class of finite simple undirected graphs, not necessarily closed under induced subgraphs. Each of the two [unary-expansion conditions](monadically-stable-and-monadically-dependent-classes.md) is equivalent to excluding a particular class of outputs of first-order transductions:

- Every unary expansion of $\mathcal C$ is stable if and only if no single transduction of $\mathcal C$ contains every finite half-graph $H_k$ among its outputs.
- Every unary expansion of $\mathcal C$ is dependent if and only if no single transduction of $\mathcal C$ contains every finite simple graph among its outputs.

The [transduction](first-order-transduction-of-graph-classes.md) fixes a finite set of unary colors and one first-order edge formula. The input graph, its coloring, and the induced subgraph selected after redefining adjacency may vary with the desired output. In particular, the obstruction in the first equivalence is a half-graph in the **output**, not necessarily a half-graph in the input edge relation.

## Depends on

- [Monadic stability and dependence via unary expansions](monadically-stable-and-monadically-dependent-classes.md)
- [First-order transductions of graph classes](first-order-transduction-of-graph-classes.md)

## Proof depends on

## Expansion

Isolate the passage from tuple witnesses to a formula on single vertices after adding unary colors (Braunfeld–Laskowski, Proposition 4.9). Then separate the graph encodings: mark the two sides of the order pattern for half-graphs; for dependence, use the finite bipartite encodings to recover arbitrary finite graphs. The colors and output formula must be uniform in the target size.

## Sources

- J. Dreier, N. Mählmann and S. Toruńczyk, “Flip-Breakability: A Combinatorial Dichotomy for Monadically Dependent Graph Classes,” STOC 2024, 1550–1560, [full version](https://arxiv.org/pdf/2403.15201v2), §1, “Monadic Stability,” footnote 3, and “Monadic Dependence” (both equivalences and the transduction convention).
- J. Gajarský et al., [“Flipper Games for Monadically Stable Graph Classes”](https://drops.dagstuhl.de/storage/00lipics/lipics-vol261-icalp2023/LIPIcs.ICALP.2023.128/LIPIcs.ICALP.2023.128.pdf), ICALP 2023, §1, p. 128:2, citing J. T. Baldwin and S. Shelah, “Second-order quantifiers and the complexity of theories,” Lemma 8.1.3 and Theorem 8.1.8, for the reduction to two single variables.
- S. Braunfeld and M. C. Laskowski, “Existential characterizations of monadic NIP,” *Communications of the American Mathematical Society* 6 (2026), 244–267, [author version](https://arxiv.org/pdf/2209.05120v3), Proposition 4.9 (the class formulation with singleton witnesses).
