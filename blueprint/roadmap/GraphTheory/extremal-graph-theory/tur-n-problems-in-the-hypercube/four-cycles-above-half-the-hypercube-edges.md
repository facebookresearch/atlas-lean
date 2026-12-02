# Erdős Problem 86 (four-cycles in dense subgraphs of the hypercube)

Let $Q_n$ be the $n$-dimensional hypercube graph. Is it true that for every $\varepsilon>0$ and all large $n$, every subgraph of $Q_n$ with at least $(\tfrac12+\varepsilon)\,n2^{n-1}$ edges contains a $C_4$?

## Literature status

**Open (source-reported).** Checked 2026-12-02. The pinned formal-conjectures file categorizes the main statement as an open research question, and the pinned Erdős Problems database lists it as open. This label records those sources' reports; no resolution is asserted.

## Depends on

- [Hypercube graph](hypercube-graph.md)

## Proof depends on

No resolution of the question is assumed.

## Expansion

This is the reading of $(\tfrac12+o(1))n2^{n-1}$ as: for each fixed $\varepsilon>0$, eventually in $n$. Upper and lower bounds for the extremal density are separate statements.

## Sources

- T. F. Bloom, Erdős Problems, Problem #86, https://www.erdosproblems.com/86.
- The Formal Conjectures Authors, formal-conjectures, `FormalConjectures/ErdosProblems/86.lean` at commit `b95b16ced8e2afdb809f0f4ce26f54d78ed680e5`, declaration `Erdos86.erdos_86`, https://github.com/google-deepmind/formal-conjectures/blob/b95b16ced8e2afdb809f0f4ce26f54d78ed680e5/FormalConjectures/ErdosProblems/86.lean (software statement under Apache License 2.0).
- Erdős Problems database, `data/problems.yaml` at commit `602f474596d89c7b6cf731f7ad9b5e893871d406`, https://github.com/teorth/erdosproblems/blob/602f474596d89c7b6cf731f7ad9b5e893871d406/data/problems.yaml, entry 86 (status record only).
