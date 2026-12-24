# Supported certain answers in weakly acyclic settings are coNP-complete in data complexity

A data exchange setting is *weakly acyclic* if its target tuple-generating dependencies (TGDs) pass the
following test. The vertices of the dependency graph are target relation positions. In each TGD, from each
body position of a frontier variable draw an ordinary edge to each head position of that variable and a
special edge to each head position of an existential variable. No directed cycle may use a special edge.

The data complexity of supported certain answers in this class is coNP-complete in the following sense:

- For **every** fixed weakly acyclic setting $\mathcal S$ and fixed first-order target query $Q$,
  $\mathrm{SCert}(\mathcal S,Q)$ belongs to coNP. Target equality-generating dependencies are allowed.
- For **some** fixed weakly acyclic setting $\mathcal S$ and fixed Boolean first-order target query $Q$,
  $\mathrm{SCert}(\mathcal S,Q)$ is coNP-hard under polynomial-time many-one reductions. The setting can
  have only source-to-target TGDs and no target dependencies.

In both bounds the input consists of a source database and a tuple of constants of the query's arity.

## Depends on

- [Supported solutions and certain answers in data exchange](supported-solution-semantics.md)
- [Weakly acyclic dependencies have polynomially bounded chase](../dependencies-and-the-chase/weakly-acyclic-dependencies-have-polynomially-bounded-chase.md)
- [The class coNP](../../../TheoryOfComputation/complexity-classes/the-classes-p-np-and-conp/co-np.md)
- [Polynomial-time many-one reduction](../../../TheoryOfComputation/np-completeness/cook-levin/binary-encoding-of-cnf-formulas/poly-many-one-red.md)

## Proof depends on

- [Data, expression and combined complexity of query evaluation](../query-language-expressiveness/data-expression-and-combined-complexity-of-query-evaluation.md)
- [3-COLOR is NP-hard](../../../TheoryOfComputation/np-completeness/graph-coloring-and-partitioning/colorings-and-partitions-into-cliques-and-subgraphs/graph-3-coloring/part-09/col3-dec-np-hard.md)

## Sources

- M. Calautti, S. Greco, C. Molinaro and I. Trubitsyna, *Querying Data Exchange Settings Beyond Positive Queries*, Theory and Practice of Logic Programming 24(2) (2024), 250–278, [authors' version, arXiv:2307.03071v1](https://arxiv.org/abs/2307.03071v1), §4, Definitions 5–6 and SCERT, p. 9, Theorems 7–8, pp. 11–13 (the lower-bound setting and query are on p. 12).
