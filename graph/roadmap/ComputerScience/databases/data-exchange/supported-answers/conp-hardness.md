# A coNP-hard supported-answer problem with no target dependencies

There exist a fixed data exchange setting $\mathcal S$ with only source-to-target tuple-generating dependencies and **no** target dependencies, and a fixed Boolean first-order target query $Q$, such that $\mathrm{SCert}(\mathcal S,Q)$ is coNP-hard under polynomial-time many-one reductions. The varying input is a source database; the candidate answer for this query is always the empty tuple. In particular, the example in Theorem 8 has a weakly acyclic set of target tuple-generating dependencies: that set is empty.

## Depends on

- [The supported-answer membership problem](supported-answer-membership.md)
- [The class coNP](../../../../TheoryOfComputation/complexity-classes/the-classes-p-np-and-conp/co-np.md)
- [Polynomial-time many-one reductions](../../../../TheoryOfComputation/complexity-classes/the-classes-p-np-and-conp/canonical-machine-complexity/np-hard.md)
- [Weakly acyclic dependencies](../../dependencies-and-the-chase/weakly-acyclic-dependencies-have-polynomially-bounded-chase.md)

## Proof depends on

- [Three-colorability as failure of supported certainty](three-coloring-counterexample.md)
- [3-COLOR is NP-complete](../../../../TheoryOfComputation/np-completeness/graph-coloring-and-partitioning/graph-3-coloring/part-09/col3-dec-np-complete.md)

## Sources

- M. Calautti, S. Greco, C. Molinaro and I. Trubitsyna, [“Querying Data Exchange Settings Beyond Positive Queries”](https://doi.org/10.1017/S1471068423000339), *Theory and Practice of Logic Programming* **24** (2024), §4, Definition 6, p. 258, and Theorem 8 with its explicit setting and Boolean query, pp. 261–262.
