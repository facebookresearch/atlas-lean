# Erdős Problem 151 (clique transversals versus independent sets in triangle-free graphs)

For a graph $G$, write $\tau(G)$ for the smallest size of a vertex set meeting each maximal clique of $G$ with two or more vertices. For each $n$, let $H(n)$ be the largest $k$ such that each $n$-vertex graph without triangles has $k$ pairwise non-adjacent vertices. Does every $n$-vertex graph $G$ satisfy $\tau(G)\le n-H(n)$?

## Literature status

**Open (source-reported).** Checked 2026-12-02. The pinned formal-conjectures file categorizes the main statement as an open research question. The pinned Erdős Problems database uses the tag 'falsifiable', meaning an unresolved question that has a finite counterexample if false. This label records those sources' reports; no resolution is asserted.

## Depends on

- [Clique transversal number](clique-transversal-number.md)
- [Clique transversal](is-clique-transversal.md)

## Proof depends on

No resolution of the question is assumed.

## Expansion

Only maximal cliques with at least two vertices must be met, so isolated vertices impose no condition. The version restricted to graphs without $K_4$ is a separate statement.

An expansion should separate the clique-transversal and extremal independence definitions from the question comparing them.

## Sources

- T. F. Bloom, Erdős Problems, Problem #151, https://www.erdosproblems.com/151.
- The Formal Conjectures Authors, formal-conjectures, `FormalConjectures/ErdosProblems/151.lean` at commit `b95b16ced8e2afdb809f0f4ce26f54d78ed680e5`, declaration `Erdos151.erdos_151`, https://github.com/google-deepmind/formal-conjectures/blob/b95b16ced8e2afdb809f0f4ce26f54d78ed680e5/FormalConjectures/ErdosProblems/151.lean (software statement under Apache License 2.0).
- Erdős Problems database, `data/problems.yaml` at commit `602f474596d89c7b6cf731f7ad9b5e893871d406`, https://github.com/teorth/erdosproblems/blob/602f474596d89c7b6cf731f7ad9b5e893871d406/data/problems.yaml, entry 151 (status record only).
- Erdős Problems database, `CONTRIBUTING.md` at commit `602f474596d89c7b6cf731f7ad9b5e893871d406`, https://github.com/teorth/erdosproblems/blob/602f474596d89c7b6cf731f7ad9b5e893871d406/CONTRIBUTING.md (definition of the status tag).
