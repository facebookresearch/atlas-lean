# Satisfiability over corresponder graphs is undecidable

**Proposition (Kuncak and Rinard).** [Satisfiability](satisfiable-over.md) of a [regular graph constraint](regular-graph-constraints-over-heaps.md) over the class of [corresponder graphs](corresponder-graphs.md) is undecidable: no algorithm decides, given a finite graph $G$, whether some corresponder graph $G_0$ admits a [homomorphism](is-hom.md) $G_0 \to G$.

The proof is a reduction from the [Post correspondence problem](../../../../TheoryOfComputation/undecidable-problems/post-correspondence-problem/exists-not-tm2-decidable-pcp.md). Given an instance $\langle v_0, w_0\rangle, \ldots, \langle v_{m-1}, w_{m-1}\rangle$ with $m \ge 2$ and every $v_i$ and $w_i$ nonempty, the reduction names the letters of each $v_i = v_i^0 \cdots v_i^{p_i - 1}$ and each $w_i = w_i^0 \cdots w_i^{q_i - 1}$, and builds from them a single graph $G$ with the property that a corresponder graph $G_0$ with $G_0 \to G$ exists exactly when the instance has a solution. A homomorphism into $G$ forces the blocks of the two chains to spell the two sides of one index sequence, the sequence being carried by the images of the $C$-nodes. Agreement of the two sides is forced not by the chains having equal length, which holds in every corresponder graph by definition, but by letter matching in $G$: the reduction puts the $s_2$-edges joining a $v$-letter node to a $w$-letter node into $G$ only when the two letters are equal, so the position-wise edges $\langle U_{2i}, L_{2i}\rangle$ and $\langle L_{2i+1}, U_{2i+1}\rangle$ of a corresponder graph can be mapped only onto equal letters. What the common chain length $2n$ contributes is that the two sides have the same total length, $\sum_j |v_{t_j}| = \sum_j |w_{t_j}| = n$.

## Depends on

- [Corresponder graphs](corresponder-graphs.md)
- [Regular graph constraints over heaps](regular-graph-constraints-over-heaps.md)
- [Satisfiability over a class](satisfiable-over.md)
- [Homomorphism](is-hom.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [The Post correspondence problem is undecidable](../../../../TheoryOfComputation/undecidable-problems/post-correspondence-problem/exists-not-tm2-decidable-pcp.md)

## Sources

- Viktor Kuncak and Martin Rinard, "Existential Heap Abstraction Entailment Is Undecidable", in *Static Analysis (SAS 2003)*, Lecture Notes in Computer Science 2694, Springer, 2003, pp. 418–438, <https://doi.org/10.1007/3-540-44898-5_24>; read in the authors' copy at <http://people.csail.mit.edu/rinard/paper/sas03.pdf>: Proposition 16 (satisfiability over corresponder graphs is undecidable).
- The earlier technical report, "Typestate Checking and Regular Graph Constraints", arXiv:cs/0408014v1, <https://arxiv.org/abs/cs/0408014v1>, Section 3.2, Proposition 35 and its proof (the reduction from the Post correspondence problem, with Figure 4 illustrating the instance $\langle c, bc\rangle, \langle ab, a\rangle$). The refereed version is "Existential Heap Abstraction Entailment Is Undecidable", in *Static Analysis (SAS 2003)*, Lecture Notes in Computer Science 2694, Springer, 2003, pp. 418–438, <https://doi.org/10.1007/3-540-44898-5_24>.
