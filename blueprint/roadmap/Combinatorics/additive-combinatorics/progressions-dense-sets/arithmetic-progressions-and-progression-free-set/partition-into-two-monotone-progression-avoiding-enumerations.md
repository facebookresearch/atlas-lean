# Erdős Problem 197 (splitting the naturals into two progression-avoiding arrangements)

Can the natural numbers be split into two disjoint sets $A$ and $B$, with union all natural numbers, such that each of $A$ and $B$ can be listed as a sequence, every element appearing exactly once, containing no monotone $3$-term arithmetic progression?

## Literature status

**Open (source-reported).** Checked 2026-12-02. The pinned formal-conjectures file categorizes the main statement as an open research question, and the pinned Erdős Problems database lists it as open. This label records those sources' reports; no resolution is asserted.

## Depends on

- [Monotone arithmetic progressions in a function](has-monotone-ap.md)

## Proof depends on

No resolution of the question is assumed.

## Expansion

A monotone $3$-term arithmetic progression is a choice of positions $i<j<k$ whose terms form an increasing or decreasing arithmetic progression. Each part is enumerated by a sequence indexed by the natural numbers.

An expansion should separate the partition and enumeration conditions from the progression-avoidance question.

## Sources

- T. F. Bloom, Erdős Problems, Problem #197, https://www.erdosproblems.com/197.
- The Formal Conjectures Authors, formal-conjectures, `FormalConjectures/ErdosProblems/197.lean` at commit `b95b16ced8e2afdb809f0f4ce26f54d78ed680e5`, declaration `Erdos197.erdos_197`, https://github.com/google-deepmind/formal-conjectures/blob/b95b16ced8e2afdb809f0f4ce26f54d78ed680e5/FormalConjectures/ErdosProblems/197.lean (software statement under Apache License 2.0).
- Erdős Problems database, `data/problems.yaml` at commit `602f474596d89c7b6cf731f7ad9b5e893871d406`, https://github.com/teorth/erdosproblems/blob/602f474596d89c7b6cf731f7ad9b5e893871d406/data/problems.yaml, entry 197 (status record only).
