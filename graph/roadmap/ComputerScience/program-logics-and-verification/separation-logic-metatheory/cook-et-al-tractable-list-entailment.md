# Cook–Haase–Ouaknine–Parkinson–Worrell polynomial symbolic-heap entailment

Entailment between symbolic heaps built from points-to atoms and acyclic list-segment predicates is decidable in polynomial time, by a graph-theoretic characterization of entailment, improving the coNP bound.

**Theorem (Cook, Haase, Ouaknine, Parkinson and Worrell, 2011).** Consider symbolic heaps $\Pi \mid \Sigma$ in which $\Pi$ is a conjunction of equalities and disequalities between variables and $\mathrm{nil}$, and $\Sigma$ is a separating conjunction of points-to atoms $x \mapsto y$ and acyclic list-segment atoms $\mathrm{ls}(x, y)$, with the precise semantics in which $\mathrm{ls}(x, y)$ denotes a nonempty or empty acyclic list from $x$ to $y$. Validity of entailments $\Pi \mid \Sigma \vdash \Pi' \mid \Sigma'$ between such symbolic heaps is decidable in polynomial time; with the satisfiability check included, the algorithm runs in time polynomial in the size of the entailment.

## Expansion

Symbolic heaps are represented as graphs whose vertices are equivalence classes of variables and whose edges are points-to and list-segment atoms. The entailment holds iff the antecedent is unsatisfiable or there is a homomorphism-like mapping of the consequent's edges onto disjoint paths of the antecedent graph, respecting allocation constraints and acyclicity; this is decided by a polynomial-time reachability and matching procedure after normalizing equalities and computing the forced disequalities.

Key unstated prerequisites needed before this node is ready for formalization:

- Graph representations of list-segment symbolic heaps and their satisfiability
- Path-matching characterization of symbolic-heap entailment

## Depends on

- [Entailment of list-segment symbolic heaps is decidable](symbolic-heaps-and-bi-abduction/entailment-of-list-segment-symbolic-heaps-is-decidable.md)

## Proof depends on

None.

## Sources

- B. Cook, C. Haase, J. Ouaknine, M. Parkinson and J. Worrell, "Tractable reasoning in a fragment of separation logic", in *CONCUR 2011 – Concurrency Theory*, Lecture Notes in Computer Science 6901, Springer (2011), 235–249, [doi:10.1007/978-3-642-23217-6_16](https://doi.org/10.1007/978-3-642-23217-6_16) (main theorem).
