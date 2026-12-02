# Erdős Problem 41 (triple-sum Sidon-type sets have small counting function infinitely often)

Let $A$ be an infinite set of natural numbers such that sums $a+b+c$ of three elements of $A$ are distinct apart from reorderings of the summands (repetition allowed). Is it true that $\liminf_{N\to\infty}|A\cap\{1,\dots,N\}|/N^{1/3}=0$?

## Literature status

**Open (source-reported).** Checked 2026-12-02. The pinned formal-conjectures file categorizes the main statement as an open research question, and the pinned Erdős Problems database lists it as open. This label records those sources' reports; no resolution is asserted.

## Depends on

- [$B_h$-set](is-bh-set.md)

## Proof depends on

No resolution of the question is assumed.

## Expansion

Two triple sums are considered the same exactly when their multisets of summands agree. The analogous statement for pairwise sums with exponent $1/2$ is a separate statement.

## Sources

- T. F. Bloom, Erdős Problems, Problem #41, https://www.erdosproblems.com/41.
- The Formal Conjectures Authors, formal-conjectures, `FormalConjectures/ErdosProblems/41.lean` at commit `b95b16ced8e2afdb809f0f4ce26f54d78ed680e5`, declaration `Erdos41.erdos_41`, https://github.com/google-deepmind/formal-conjectures/blob/b95b16ced8e2afdb809f0f4ce26f54d78ed680e5/FormalConjectures/ErdosProblems/41.lean (software statement under Apache License 2.0).
- Erdős Problems database, `data/problems.yaml` at commit `602f474596d89c7b6cf731f7ad9b5e893871d406`, https://github.com/teorth/erdosproblems/blob/602f474596d89c7b6cf731f7ad9b5e893871d406/data/problems.yaml, entry 41 (status record only).
