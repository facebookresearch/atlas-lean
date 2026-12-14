# Regular graph constraints over heaps

A regular graph constraint is a finite pointer graph $G'$ of the kind defined below. A graph $G$ satisfies it exactly when a homomorphism from $G$ to $G'$ exists. Only the root may map to the target root, and only the null node may map to the target null node. Neither graph is required to be a heap.

**Graphs and heaps.** A [*graph*](pointer-graph.md) is a structure $G = \langle V, s_1, s_2, \mathrm{null}, \mathrm{root} \rangle$ with a finite set $V$ of nodes, distinct constants $\mathrm{root}, \mathrm{null} \in V$ and two edge relations $s_1, s_2 \subseteq V \times V$ (two pointer fields) such that, for $i \in \{1, 2\}$, $\langle \mathrm{null}, x \rangle \in s_i$ iff $x = \mathrm{null}$. A [*heap*](is-heap.md) is a graph in which $s_1$ and $s_2$ are total functions and every node other than $\mathrm{null}$ is reachable from $\mathrm{root}$ by a path of zero or more edges, each from either relation.

**Homomorphisms.** A map $h \colon V \to V'$ is a [homomorphism](is-hom.md) from $G$ to $G' = \langle V', s'_1, s'_2, \mathrm{null}', \mathrm{root}' \rangle$ if every $\langle x, y \rangle \in s_i$ satisfies $\langle h(x), h(y) \rangle \in s'_i$ for $i \in \{1, 2\}$, $h(x) = \mathrm{root}'$ iff $x = \mathrm{root}$, and $h(x) = \mathrm{null}'$ iff $x = \mathrm{null}$. Write $G \to G'$ exactly when $G$ *satisfies the constraint* $G'$.

**Decision problems.** For any class $\mathcal C$ of graphs (a predicate on graphs), $G'$ is [*satisfiable over*](satisfiable-over.md) $\mathcal C$ if $H \to G'$ for some $H \in \mathcal C$, and $G_1$ [*implies* $G_2$ *over* $\mathcal C$](implies-over.md) if every $H \in \mathcal C$ with $H \to G_1$ satisfies $H \to G_2$. The [implication problem](implication-problem.md) over $\mathcal C$ has as its yes-instances exactly the pairs $(G_1,G_2)$ with $G_1$ implying $G_2$ over $\mathcal C$.

## Sources

- Viktor Kuncak and Martin Rinard, "Existential Heap Abstraction Entailment Is Undecidable", in *Static Analysis (SAS 2003)*, Lecture Notes in Computer Science 2694, Springer, 2003, pp. 418–438, <https://doi.org/10.1007/3-540-44898-5_24>; read in the authors' copy at <http://people.csail.mit.edu/rinard/paper/sas03.pdf>: Definitions 1, 2 and 4–7 (graphs, heaps, constraints, homomorphisms, satisfiability and implication) in Section 2, and Section 2.4 (satisfiability over heaps), in its numbering. See also the authors' technical report, "Typestate Checking and Regular Graph Constraints", arXiv:cs/0408014v1, <https://arxiv.org/abs/cs/0408014v1>, §§2.2–2.3, Definitions 1, 2, 6, 7, 10 and 11.
