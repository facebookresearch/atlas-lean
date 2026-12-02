# Erdős Problem 159 (Ramsey numbers of the four-cycle against cliques)

Let $R(C_4,K_n)$ be the least $N$ such that every graph on $N$ vertices contains a four-cycle or has an independent set of $n$ vertices. Are there constants $c>0$ and $C$ such that $R(C_4,K_n)\le Cn^{2-c}$ for all $n\ge1$?

## Literature status

**Open (source-reported).** Checked 2026-12-02. The pinned formal-conjectures file categorizes the main statement as an open research question, and the pinned Erdős Problems database lists it as open. This label records those sources' reports; no resolution is asserted.

## Depends on

- [Ramsey number of a pair of graphs](graph-pair-ramsey.md)

## Proof depends on

No resolution of the question is assumed.

## Expansion

The four-cycle need not be induced.

An expansion should reuse the graph-pair Ramsey number and record the quantifiers in the power-saving question.

## Sources

- T. F. Bloom, Erdős Problems, Problem #159, https://www.erdosproblems.com/159.
- The Formal Conjectures Authors, formal-conjectures, `FormalConjectures/ErdosProblems/159.lean` at commit `b95b16ced8e2afdb809f0f4ce26f54d78ed680e5`, declaration `Erdos159.erdos_159`, https://github.com/google-deepmind/formal-conjectures/blob/b95b16ced8e2afdb809f0f4ce26f54d78ed680e5/FormalConjectures/ErdosProblems/159.lean (software statement under Apache License 2.0).
- Erdős Problems database, `data/problems.yaml` at commit `602f474596d89c7b6cf731f7ad9b5e893871d406`, https://github.com/teorth/erdosproblems/blob/602f474596d89c7b6cf731f7ad9b5e893871d406/data/problems.yaml, entry 159 (status record only).
