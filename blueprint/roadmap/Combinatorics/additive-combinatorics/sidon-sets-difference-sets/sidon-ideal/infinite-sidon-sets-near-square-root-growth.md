# Erdős Problem 39 (infinite Sidon sets of near square-root growth)

Is there an infinite Sidon set $A$ of natural numbers such that for every real $\varepsilon>0$ there is $c_\varepsilon>0$ with $|A\cap\{1,\dots,N\}|\ge c_\varepsilon N^{1/2-\varepsilon}$ for all sufficiently large $N$?

## Literature status

**Open (source-reported).** Checked 2026-12-01. The pinned formal-conjectures file categorizes the main statement as an open research question, and the pinned Erdős Problems database lists it as open. This label records those sources' reports; no resolution is asserted.

## Depends on

- [Sidon set](../sidon-sets/is-sidon.md)

## Proof depends on

No resolution of the question is assumed.

## Expansion

A single set $A$ must work for every $\varepsilon$. The case $\varepsilon=0$, a counting function of order $N^{1/2}$, is a different question and is not part of this one. Constructions of infinite Sidon sets with smaller counting functions, such as order $N^{1/3}$, are separate statements and would need pages of their own.

## Sources

- T. F. Bloom, Erdős Problems, Problem #39, https://www.erdosproblems.com/39.
- The Formal Conjectures Authors, formal-conjectures, `FormalConjectures/ErdosProblems/39.lean` at commit `b95b16ced8e2afdb809f0f4ce26f54d78ed680e5`, declaration `Erdos39.erdos_39`, https://github.com/google-deepmind/formal-conjectures/blob/b95b16ced8e2afdb809f0f4ce26f54d78ed680e5/FormalConjectures/ErdosProblems/39.lean (software statement under Apache License 2.0).
- Erdős Problems database, `data/problems.yaml` at commit `602f474596d89c7b6cf731f7ad9b5e893871d406`, https://github.com/teorth/erdosproblems/blob/602f474596d89c7b6cf731f7ad9b5e893871d406/data/problems.yaml, entry 39 (status record only).
