# Erdős Problem 5 (normalized prime gaps converging to a prescribed value)

Let $p_n$ denote the $n$-th prime, with $p_1=2$. For every real number $C\ge0$, is there a strictly increasing sequence of indices $2\le n_1<n_2<\cdots$ such that $(p_{n_i+1}-p_{n_i})/\log n_i\to C$ as $i\to\infty$?

## Literature status

**Open (source-reported).** Checked 2026-12-01. The pinned formal-conjectures file categorizes the main statement as an open research question, and the pinned Erdős Problems database lists it as open. This label records those sources' reports; no resolution is asserted. Results about parts of the limit set would not settle the question for every $C$.

## Depends on

- [Prime gap](prime-gap.md). The linked definition uses zero-based indexing; this question indexes primes from $1$.

## Proof depends on

No resolution of the question is assumed.

## Expansion

Since every gap $p_{n+1}-p_n$ is positive, every finite limit point of $(p_{n+1}-p_n)/\log n$ is at least $0$, so the question asks whether the set of finite limit points is exactly $[0,\infty)$. The value $\infty$ is a separate statement and is not part of this question. Statements that particular values, an interval, or a set of positive measure lie in the limit set are separate statements and would need pages of their own.

## Sources

- T. F. Bloom, Erdős Problems, Problem #5, https://www.erdosproblems.com/5.
- The Formal Conjectures Authors, formal-conjectures, `FormalConjectures/ErdosProblems/5.lean` at commit `b95b16ced8e2afdb809f0f4ce26f54d78ed680e5`, declaration `Erdos5.erdos_5`, https://github.com/google-deepmind/formal-conjectures/blob/b95b16ced8e2afdb809f0f4ce26f54d78ed680e5/FormalConjectures/ErdosProblems/5.lean (software statement under Apache License 2.0).
- Erdős Problems database, `data/problems.yaml` at commit `602f474596d89c7b6cf731f7ad9b5e893871d406`, https://github.com/teorth/erdosproblems/blob/602f474596d89c7b6cf731f7ad9b5e893871d406/data/problems.yaml, entry 5 (status record only).
