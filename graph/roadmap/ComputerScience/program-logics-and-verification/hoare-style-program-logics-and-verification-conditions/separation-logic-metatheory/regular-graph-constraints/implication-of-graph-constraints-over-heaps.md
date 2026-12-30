# Implication of regular graph constraints over heaps is undecidable

Write $H\to G$ when there is a homomorphism from $H$ to $G$ preserving the two edge labels and sending only the root to the root and only the null vertex to the null vertex.

**Theorem.** There is no algorithm that, given two finite pointer graphs $G_1$ and $G_2$, decides whether

$$
\forall H\in\mathcal H,\qquad (H\to G_1)\ \Longrightarrow\ (H\to G_2),
$$

where $\mathcal H$ is the class of heaps. The input graphs $G_1$ and $G_2$ need not themselves be heaps.

## Proof sketch

Take the fixed graphs $P,Q$ that characterize corresponder graphs among heaps: a heap $H$ is a corresponder graph exactly when $H\to P$ and $H\nrightarrow Q$. Here $\nrightarrow$ means that no homomorphism exists. For any input constraint graph $G$, form the graph product $G\times P$. A heap is a counterexample to the implication from $G\times P$ to $Q$ exactly when it maps to both $G$ and $P$ but not to $Q$. Thus the implication fails exactly when some corresponder graph maps to $G$. A decision procedure for heap implication would decide the latter satisfiability problem by negating its answer.

## Depends on

- [Graph](pointer-graph.md)
- [Heap](is-heap.md)
- [Regular graph constraints over heaps](regular-graph-constraints-over-heaps.md)
- [The implication problem over a class](implication-problem.md)
- [Decidability by multi-stack machines](../../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Corresponder graph satisfiability is undecidable](corresponder-graph-satisfiability-is-undecidable.md)
- [Fixed graph constraints characterize corresponder graphs](fixed-constraints-characterize-corresponder-graphs.md)
- [Graph products express conjunction](graph-products-express-conjunction.md)

## Remarks

The heap restriction is essential: implication over all finite pointer graphs is equivalent to the existence of a homomorphism from $G_1$ to $G_2$ (Proposition 22). Satisfiability of a single regular graph constraint over heaps is decidable (Proposition 23). The cited version is an unrefereed technical report.

## Sources

- Viktor Kuncak and Martin Rinard, *Typestate Checking and Regular Graph Constraints*, MIT-LCS-TR-863, 2002, [arXiv version 1](https://arxiv.org/pdf/cs/0408014v1). Section 3 opening, p. 8, states the theorem and the two-step reduction; Section 1, p. 2, describes the counterexample construction. See also Propositions 22, 23, 25, 35, and 37.
