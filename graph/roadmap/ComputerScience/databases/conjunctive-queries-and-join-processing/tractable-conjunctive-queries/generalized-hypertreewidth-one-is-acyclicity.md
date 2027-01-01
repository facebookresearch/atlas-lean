# Generalized hypertreewidth at most one is acyclicity

A conjunctive query whose body has at least one atom has generalized hypertreewidth at most $1$ if and only if it is acyclic, that is, its hypergraph $H_q$
(variables as vertices, the variable sets of the atoms as hyperedges) has a join tree: a tree on the hyperedges in
which, for each variable that occurs in the body, the hyperedges containing it form a connected subtree. So, among conjunctive queries whose body has at least one atom, $\mathrm{GHW}(1)$ is the class
of acyclic ones. A query whose atoms have no variables, such as $\mathrm{Answer}() \mathrel{:-} R(a)$, has
width $0$. The query with an empty body also has width $0$, but its hypergraph has no hyperedge and so no join tree.

## Depends on

- [Hypergraph](../generalized-hypertree-decompositions/hypergraph.md)
- [Generalized Hypertreewidth](../generalized-hypertree-decompositions/generalized-hypertreewidth-2.md)
- [GHW](../generalized-hypertree-decompositions/ghw.md)
- [Characterizations of acyclic database schemas](../join-processing/characterizations-of-acyclic-database-schemas.md)

## Proof depends on

- [Generalized Hypertree Decomposition](../generalized-hypertree-decompositions/generalized-hypertree-decomposition.md)
- [Width](../generalized-hypertree-decompositions/width.md)

## Sources

- M. Arenas, P. Barceló, L. Libkin, W. Martens and A. Pieris, *Database Theory: Querying Data*, preliminary version of 19 August 2022, open access at <https://github.com/pdm-book/community>, Definitions 18.2 and 18.4 (pp. 152–154) and Proposition 22.3 (p. 185).
