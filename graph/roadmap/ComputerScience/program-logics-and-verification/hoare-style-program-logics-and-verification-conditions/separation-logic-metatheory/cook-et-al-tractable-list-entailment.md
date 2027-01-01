# Cook–Haase–Ouaknine–Parkinson–Worrell polynomial symbolic-heap entailment

Entailment between symbolic heaps built from points-to atoms and acyclic list-segment predicates is decidable in polynomial time, by a graph-theoretic characterization of entailment, improving the coNP bound.

**Theorem (Cook, Haase, Ouaknine, Parkinson and Worrell, 2011).** Consider symbolic heaps $\Pi \mid \Sigma$ in which $\Pi$ is a conjunction of equalities and disequalities between variables and $\mathrm{nil}$, and $\Sigma$ is a separating conjunction of points-to atoms $x \mapsto y$ and acyclic list-segment atoms $\mathrm{ls}(x, y)$, with the precise semantics in which $\mathrm{ls}(x, y)$ denotes a nonempty or empty acyclic list from $x$ to $y$. Validity of entailments $\Pi \mid \Sigma \vdash \Pi' \mid \Sigma'$ between such symbolic heaps is decidable in polynomial time; with the satisfiability check included, the algorithm runs in time polynomial in the size of the entailment.

## Expansion

Symbolic heaps are represented as graphs whose vertices are the equivalence classes of the variables of the entailment and whose edges are the points-to and list-segment atoms. If the antecedent is unsatisfiable, the entailment holds. Otherwise the graphs are brought, in polynomial time, into a normal form: the equalities and disequalities that the heap forces are made explicit, and two distinct vertices are joined by at most one loop-free path. An entailment between satisfiable symbolic heaps is then tested on one map, the map that sends each vertex of the consequent's graph to the vertex of the antecedent's graph with the same variables. The conditions are:

- the map is defined and preserves the disequalities, so that the pure part $\Pi'$ follows;
- a points-to edge goes to a points-to edge, that is, to a single cell that the antecedent guarantees;
- a list-segment edge goes to a path of points-to and list-segment edges, which has length zero if the end points are equal;
- different edges go to paths without a common edge, and different allocated vertices go to different vertices.

These conditions are checked in polynomial time by searching for paths: the map is determined by the variables, and by the normal form there is only one candidate for each path. A list-segment edge of the antecedent does not suffice for a points-to edge, even between distinct vertices: $x \ne y \mid \mathrm{ls}(x, y)$ does not entail $x \mapsto y$, because the list may have two cells. The source proves this criterion for a semantics in which the heap may contain further cells, and only outlines the changes for the precise semantics above: the paths together must use every edge of the antecedent's graph, and a path from $x$ to $y$ may serve for $\mathrm{ls}(x, y)$ only if the antecedent guarantees that it is acyclic, its end point $y$ lying outside the cells of the path. For instance, $\mathrm{ls}(x, y) * \mathrm{ls}(y, z)$ does not entail $\mathrm{ls}(x, z)$, because $z$ may be the address of a cell of the first list.

Key unstated prerequisites needed before this node is ready for formalization:

- Graph representations of list-segment symbolic heaps and their satisfiability
- Characterization of symbolic-heap entailment by homomorphisms between graphs in normal form, with the covering and acyclicity conditions of the precise semantics

## Depends on

- [Entailment of list-segment symbolic heaps is decidable](symbolic-heaps-and-bi-abduction/entailment-of-list-segment-symbolic-heaps-is-decidable.md)

## Proof depends on

None.

## Sources

- B. Cook, C. Haase, J. Ouaknine, M. Parkinson and J. Worrell, "Tractable reasoning in a fragment of separation logic", in *CONCUR 2011 – Concurrency Theory*, Lecture Notes in Computer Science 6901, Springer (2011), 235–249, [doi:10.1007/978-3-642-23217-6_16](https://doi.org/10.1007/978-3-642-23217-6_16) (Section 3 for the normal form; Table 3, Proposition 21 and Theorem 24 for the homomorphism criterion and the polynomial bound; the end of Section 4 for the precise semantics).
