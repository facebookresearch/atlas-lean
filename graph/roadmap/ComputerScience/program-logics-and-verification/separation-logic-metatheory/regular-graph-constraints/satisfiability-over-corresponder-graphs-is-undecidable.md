# Satisfiability over corresponder graphs is undecidable

**Proposition (Kuncak and Rinard).** [Satisfiability](satisfiable-over.md) of a [regular graph constraint](regular-graph-constraints-over-heaps.md) over the class of [corresponder graphs](corresponder-graphs.md) is undecidable: no algorithm decides, given a finite graph $G$, whether some corresponder graph $G_0$ admits a [homomorphism](is-hom.md) $G_0 \to G$.

The proof is a reduction from the [Post correspondence problem](../../../../TheoryOfComputation/undecidable-problems/post-correspondence-problem/exists-not-tm2-decidable-pcp.md). Given an instance $\langle v_0, w_0\rangle, \ldots, \langle v_{m-1}, w_{m-1}\rangle$ with $m \ge 2$ and every $v_i$ and $w_i$ nonempty, the reduction names the letters of each $v_i = v_i^0 \cdots v_i^{p_i - 1}$ and each $w_i = w_i^0 \cdots w_i^{q_i - 1}$, and builds from them a single graph $G$ with the property that a corresponder graph $G_0$ with $G_0 \to G$ exists exactly when the instance has a solution. The parameters of a corresponder graph cut its upper and lower chains into blocks, and a homomorphism into $G$ forces those blocks to spell the two sides of one index sequence; the two chains have equal length, so the sides agree exactly when the sequence solves the instance.

## Depends on

- [Corresponder graphs](corresponder-graphs.md)
- [Regular graph constraints over heaps](regular-graph-constraints-over-heaps.md)
- [Satisfiability over a class](satisfiable-over.md)
- [Homomorphism](is-hom.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [The Post correspondence problem is undecidable](../../../../TheoryOfComputation/undecidable-problems/post-correspondence-problem/exists-not-tm2-decidable-pcp.md)

## Sources

- Viktor Kuncak and Martin Rinard, "Typestate Checking and Regular Graph Constraints", arXiv:cs/0408014v1, <https://arxiv.org/abs/cs/0408014v1>, Section 3.2, Proposition 35 and its proof (the reduction from the Post correspondence problem, with Figure 4 illustrating the instance $\langle c, bc\rangle, \langle ab, a\rangle$). The refereed version is "Existential Heap Abstraction Entailment Is Undecidable", in *Static Analysis (SAS 2003)*, Lecture Notes in Computer Science 2694, Springer, 2003, pp. 418–438, <https://doi.org/10.1007/3-540-44898-5_24>.
