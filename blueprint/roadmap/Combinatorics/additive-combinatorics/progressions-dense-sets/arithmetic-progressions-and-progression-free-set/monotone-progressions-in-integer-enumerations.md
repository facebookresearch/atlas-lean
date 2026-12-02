# Erdős Problem 195 (monotone progressions in arrangements of the integers)

Arrange the integers as a sequence $a_1,a_2,\dots$ in which every integer appears exactly once. What is the largest $k$ such that every such arrangement contains a monotone $k$-term arithmetic progression, that is, indices $i_1<\dots<i_k$ such that $a_{i_1},\dots,a_{i_k}$ is an increasing or decreasing arithmetic progression?

## Literature status

**Open (source-reported).** Checked 2026-12-02. The pinned formal-conjectures file categorizes the main statement as an open research question asking for a value, and the pinned Erdős Problems database lists it as open. This label records those sources' reports; no resolution is asserted.

## Depends on

- [Monotone arithmetic progressions in a function](has-monotone-ap.md)

## Proof depends on

No resolution of the question is assumed.

## Expansion

The enumeration is one-sided, indexed by the natural numbers; a doubly infinite arrangement is not the convention used here.

An expansion should separate one-sided integer enumerations from the inquiry about the largest unavoidable progression length.

## Sources

- T. F. Bloom, Erdős Problems, Problem #195, https://www.erdosproblems.com/195.
- The Formal Conjectures Authors, formal-conjectures, `FormalConjectures/ErdosProblems/195.lean` at commit `b95b16ced8e2afdb809f0f4ce26f54d78ed680e5`, declaration `Erdos195.erdos_195`, https://github.com/google-deepmind/formal-conjectures/blob/b95b16ced8e2afdb809f0f4ce26f54d78ed680e5/FormalConjectures/ErdosProblems/195.lean (software statement under Apache License 2.0).
- Erdős Problems database, `data/problems.yaml` at commit `602f474596d89c7b6cf731f7ad9b5e893871d406`, https://github.com/teorth/erdosproblems/blob/602f474596d89c7b6cf731f7ad9b5e893871d406/data/problems.yaml, entry 195 (status record only).
- Sarosh Adenwalla, *Avoiding Monotone Arithmetic Progressions in Permutations of Integers*, arXiv:2211.04451v7 (2024), Introduction and Theorem 1, https://arxiv.org/abs/2211.04451v7 (enumeration convention).
