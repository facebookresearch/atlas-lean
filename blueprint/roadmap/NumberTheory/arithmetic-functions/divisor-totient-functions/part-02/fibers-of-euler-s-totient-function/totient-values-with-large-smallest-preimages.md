# Erdős Problem 51 (totient values whose smallest preimage is large)

Is there an infinite set $A$ of natural numbers such that every $a\in A$ is a value of Euler's totient function $\varphi$ and, writing $n_a$ for the least $n$ with $\varphi(n)=a$, we have $n_a/a\to\infty$ as $a\to\infty$ through $A$?

## Literature status

**Open (source-reported).** Checked 2026-12-02. The pinned formal-conjectures file categorizes the main statement as an open research question, and the pinned Erdős Problems database lists it as open. This label records those sources' reports; no resolution is asserted.

## Depends on

- [Euler's totient function](../../euler-totient.md)

## Proof depends on

No resolution of the question is assumed.

## Expansion

The limit is taken along $A$ in increasing order.

## Sources

- T. F. Bloom, Erdős Problems, Problem #51, https://www.erdosproblems.com/51.
- The Formal Conjectures Authors, formal-conjectures, `FormalConjectures/ErdosProblems/51.lean` at commit `b95b16ced8e2afdb809f0f4ce26f54d78ed680e5`, declaration `Erdos51.erdos_51`, https://github.com/google-deepmind/formal-conjectures/blob/b95b16ced8e2afdb809f0f4ce26f54d78ed680e5/FormalConjectures/ErdosProblems/51.lean (software statement under Apache License 2.0).
- Erdős Problems database, `data/problems.yaml` at commit `602f474596d89c7b6cf731f7ad9b5e893871d406`, https://github.com/teorth/erdosproblems/blob/602f474596d89c7b6cf731f7ad9b5e893871d406/data/problems.yaml, entry 51 (status record only).
