# Erdős Problem 60 (many four-cycles just above the extremal number)

Is there $c>0$ such that for all large $n$, every graph on $n$ vertices with more than $\mathrm{ex}(n;C_4)$ edges contains at least $c\,n^{1/2}$ copies of $C_4$?

## Literature status

**Open (source-reported).** Checked 2026-12-02. The pinned formal-conjectures file categorizes the main statement as an open research question, and the pinned Erdős Problems database lists it as open. This label records those sources' reports; no resolution is asserted.

## Depends on

- [Extremal number for one forbidden graph](../extremal-number-for-one-forbidden-graph.md)

## Proof depends on

No resolution of the question is assumed.

## Expansion

Here $\mathrm{ex}(n;C_4)$ is the largest number of edges of a graph on $n$ vertices with no $C_4$ subgraph, and copies are counted as subgraphs isomorphic to $C_4$, not necessarily induced. A positive answer implies weaker statements, such as at least two copies for all large $n$, or the same bound along special values of $n$; these would need pages of their own.

## Sources

- T. F. Bloom, Erdős Problems, Problem #60, https://www.erdosproblems.com/60.
- The Formal Conjectures Authors, formal-conjectures, `FormalConjectures/ErdosProblems/60.lean` at commit `b95b16ced8e2afdb809f0f4ce26f54d78ed680e5`, declaration `Erdos60.erdos_60`, https://github.com/google-deepmind/formal-conjectures/blob/b95b16ced8e2afdb809f0f4ce26f54d78ed680e5/FormalConjectures/ErdosProblems/60.lean (software statement under Apache License 2.0).
- Erdős Problems database, `data/problems.yaml` at commit `602f474596d89c7b6cf731f7ad9b5e893871d406`, https://github.com/teorth/erdosproblems/blob/602f474596d89c7b6cf731f7ad9b5e893871d406/data/problems.yaml, entry 60 (status record only).
