# Erdős Problem 17 (infinitely many cluster primes)

Call a prime $p$ a cluster prime if every even integer $n$ with $0<n\le p-3$ equals $q_1-q_2$ for some primes $q_1,q_2\le p$. Are there infinitely many cluster primes?

## Literature status

**Open (source-reported).** Checked 2026-12-01. The pinned formal-conjectures file categorizes the main statement as an open research question, and the pinned Erdős Problems database lists it as open. This label records those sources' reports; no resolution is asserted.

## Depends on

Only the standard notions stated above are used.

## Proof depends on

No resolution of the question is assumed.

## Expansion

Whether $n=0$ is included does not matter, since $0=q-q$ for any prime $q\le p$. The primes $2$ and $3$ satisfy the condition vacuously, which does not affect the question. Bounds on the number of cluster primes up to $x$ are separate statements and would need pages of their own.

## Sources

- T. F. Bloom, Erdős Problems, Problem #17, https://www.erdosproblems.com/17.
- The Formal Conjectures Authors, formal-conjectures, `FormalConjectures/ErdosProblems/17.lean` at commit `b95b16ced8e2afdb809f0f4ce26f54d78ed680e5`, declaration `Erdos17.erdos_17`, https://github.com/google-deepmind/formal-conjectures/blob/b95b16ced8e2afdb809f0f4ce26f54d78ed680e5/FormalConjectures/ErdosProblems/17.lean (software statement under Apache License 2.0).
- Erdős Problems database, `data/problems.yaml` at commit `602f474596d89c7b6cf731f7ad9b5e893871d406`, https://github.com/teorth/erdosproblems/blob/602f474596d89c7b6cf731f7ad9b5e893871d406/data/problems.yaml, entry 17 (status record only).
