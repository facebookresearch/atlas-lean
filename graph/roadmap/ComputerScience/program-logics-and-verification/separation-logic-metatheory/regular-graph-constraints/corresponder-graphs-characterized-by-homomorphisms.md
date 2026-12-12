# Corresponder graphs are characterized by homomorphisms to finitely many fixed graphs

**Proposition (Kuncak and Rinard).** There are a fixed graph $P$ and finitely many fixed graphs $Q_0, \ldots, Q_{16}$, whose disjunction is written $Q$, such that for every heap $G_0$,

$$G_0 \to (P \wedge \lnot Q) \quad \text{iff} \quad G_0 \text{ is a corresponder graph},$$

where the right-hand side is being a [corresponder graph](corresponder-graphs.md); that is, $G_0$ is a corresponder graph exactly when there is a [homomorphism](is-hom.md) $G_0 \to P$ and there is no homomorphism $G_0 \to Q_i$ for any $0 \le i \le 16$.

So the class of corresponder graphs is cut out of the heaps by one constraint together with the negations of seventeen others. This is what lets the undecidability of [satisfiability over corresponder graphs](satisfiability-over-corresponder-graphs-is-undecidable.md) be transported to a question about [implication](implies-over.md) between two constraints, since a failed implication is exactly a heap satisfying one constraint and not another.

## Depends on

- [Corresponder graphs](corresponder-graphs.md)
- [Regular graph constraints over heaps](regular-graph-constraints-over-heaps.md)
- [Homomorphism](is-hom.md)
- [Heap](is-heap.md)

## Proof depends on

None.

## Remarks

The source states the equivalence as displayed above and proves it in both directions: from a corresponder graph it exhibits the homomorphism into $P$ explicitly on the three chains and rules out each $Q_i$, and conversely it reconstructs the parameters $n$, $k$, $u_i$ and $l_i$ from a heap satisfying the conjunction, concluding that the heap is isomorphic to the corresponding $\mathrm{CG}$. The graphs $P$ and $Q_0, \ldots, Q_{16}$ are given by figures rather than by formulas, and are not reproduced here.

## Sources

- Viktor Kuncak and Martin Rinard, "Existential Heap Abstraction Entailment Is Undecidable", in *Static Analysis (SAS 2003)*, Lecture Notes in Computer Science 2694, Springer, 2003, pp. 418–438, <https://doi.org/10.1007/3-540-44898-5_24>; read in the authors' copy at <http://people.csail.mit.edu/rinard/paper/sas03.pdf>: Proposition 17 (the characterization; the refereed version gives only a proof sketch and defers the details to the technical report).
- The earlier technical report, "Typestate Checking and Regular Graph Constraints", arXiv:cs/0408014v1, <https://arxiv.org/abs/cs/0408014v1>, Section 3.3, Proposition 37 with its proof, and the figures defining $P$ and $Q_0$ through $Q_{16}$. The refereed version is "Existential Heap Abstraction Entailment Is Undecidable", in *Static Analysis (SAS 2003)*, Lecture Notes in Computer Science 2694, Springer, 2003, pp. 418–438, <https://doi.org/10.1007/3-540-44898-5_24>.
