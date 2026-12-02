# Erdős Problem 233 (sum of squares of prime gaps)

With $p_n$ the $n$-th prime and $d_n=p_{n+1}-p_n$, is there a constant $C$ such that the squared gaps satisfy $\sum_{n\le N}d_n^2\le CN(\log N)^2$ for all large $N$?

## Literature status

**Open (source-reported).** Checked 2026-12-02. The pinned formal-conjectures file categorizes the main statement as an open research question, and the pinned Erdős Problems database lists it as open. This label records those sources' reports; no resolution is asserted.

## Depends on

- [Prime gap](prime-gap.md)

## Proof depends on

No resolution of the question is assumed.

## Expansion

Weaker upper bounds with higher powers of $\log N$ are separate statements.

An expansion should separate the quadratic gap sum from the proposed asymptotic upper bound.

## Sources

- T. F. Bloom, Erdős Problems, Problem #233, https://www.erdosproblems.com/233.
- The Formal Conjectures Authors, formal-conjectures, `FormalConjectures/ErdosProblems/233.lean` at commit `b95b16ced8e2afdb809f0f4ce26f54d78ed680e5`, declaration `Erdos233.erdos_233`, https://github.com/google-deepmind/formal-conjectures/blob/b95b16ced8e2afdb809f0f4ce26f54d78ed680e5/FormalConjectures/ErdosProblems/233.lean (software statement under Apache License 2.0).
- Erdős Problems database, `data/problems.yaml` at commit `602f474596d89c7b6cf731f7ad9b5e893871d406`, https://github.com/teorth/erdosproblems/blob/602f474596d89c7b6cf731f7ad9b5e893871d406/data/problems.yaml, entry 233 (status record only).
