# Implication of regular graph constraints over heaps is undecidable

Whether every heap satisfying one regular graph constraint also satisfies another is undecidable, although satisfiability over heaps and implication over arbitrary graphs are decidable.

**Theorem.** The [implication problem](implication-problem.md) for [regular graph constraints](regular-graph-constraints-over-heaps.md) over the class of heaps is undecidable: no algorithm decides, given finite graphs $G_1$ and $G_2$, whether every heap $H$ with $H \to G_1$ also satisfies $H \to G_2$.

## Depends on

- [Regular graph constraints over heaps](regular-graph-constraints-over-heaps.md)
- [The implication problem over a class](implication-problem.md)
- [Implication over a class](implies-over.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Satisfiability over corresponder graphs is undecidable](satisfiability-over-corresponder-graphs-is-undecidable.md)
- [Corresponder graphs are characterized by homomorphisms to finitely many fixed graphs](corresponder-graphs-characterized-by-homomorphisms.md)

## Proof outline

The two prerequisites combine directly. Let $P$ and $Q$ be the fixed graphs that [characterize the corresponder graphs](corresponder-graphs-characterized-by-homomorphisms.md), and for a given constraint $G$ consider the implication

$$(G \times P) \Rightarrow Q,$$

where $\times$ is the product of graphs, which expresses conjunction. A heap $G_0$ is a counterexample to this implication exactly when $G_0$ is a corresponder graph with $G_0 \to G$: from left to right, $G_0 \to G \times P$ and $\lnot(G_0 \to Q)$ give both halves of the characterization, hence that $G_0$ is a corresponder graph, and also $G_0 \to G$; from right to left, a corresponder graph satisfying $G$ maps into $P$ and not into $Q$, so it maps into $G \times P$ and witnesses the failure. Deciding implication would therefore decide [satisfiability over corresponder graphs](satisfiability-over-corresponder-graphs-is-undecidable.md), which is undecidable.

The technical report states that implication is [co-recognizable](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-co-recognizable.md) as well as undecidable, where the refereed paper states only undecidability; the elementary argument is not spelled out in either and is this: implication fails exactly when some heap is a counterexample, heaps are finite graphs that can be enumerated, and whether a heap $H$ maps homomorphically to a finite graph can be decided by trying every map.

## Remarks

The conference paper draws the consequence that there is no complete algorithm for statically checking procedure preconditions or postconditions expressed by regular graph constraints; the technical report states it for procedure preconditions or data-structure invariants in any specification language at least as expressive as regular graph constraints. The abstract of the technical report presents the result as a contrast to existential monadic second-order logic, which is strictly more expressive.

## Sources

- Viktor Kuncak and Martin Rinard, "Existential Heap Abstraction Entailment Is Undecidable", in *Static Analysis (SAS 2003)*, Lecture Notes in Computer Science 2694, Springer, 2003, pp. 418–438, <https://doi.org/10.1007/3-540-44898-5_24>; read in the authors' copy at <http://people.csail.mit.edu/rinard/paper/sas03.pdf>: Definitions 1, 2 and 4–7 in Section 2 and Theorem 14 (implication over heaps), in its numbering. Also read: the earlier technical report, "Typestate Checking and Regular Graph Constraints", arXiv:cs/0408014v1, <https://arxiv.org/abs/cs/0408014v1>, where the result is Theorem 38 in Section 3.4, proved from Propositions 35 and 37.
