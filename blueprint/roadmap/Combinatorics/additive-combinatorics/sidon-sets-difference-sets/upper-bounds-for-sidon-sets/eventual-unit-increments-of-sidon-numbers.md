# Erdős Problem 155 (Sidon numbers increase by at most one over short ranges)

Write $F(N)$ for the maximum number of elements of a Sidon set inside $\{1,\dots,N\}$. Given any $k\ge1$, does $F(N+k)\le F(N)+1$ hold once $N$ is large enough?

## Literature status

**Open (source-reported).** Checked 2026-12-02. The pinned formal-conjectures file categorizes the main statement as an open research question, and the pinned Erdős Problems database lists it as open. This label records those sources' reports; no resolution is asserted.

## Depends on

- [Largest Sidon subset of $\{1, \dots, N\}$ (Green's Problem 31)](max-sidon-subset-size.md)

## Proof depends on

No resolution of the question is assumed.

## Expansion

The threshold $N_0$ may depend on $k$.

An expansion should reuse the extremal Sidon count and record the dependence of the threshold on the fixed increment.

## Sources

- T. F. Bloom, Erdős Problems, Problem #155, https://www.erdosproblems.com/155.
- The Formal Conjectures Authors, formal-conjectures, `FormalConjectures/ErdosProblems/155.lean` at commit `b95b16ced8e2afdb809f0f4ce26f54d78ed680e5`, declaration `Erdos155.erdos_155`, https://github.com/google-deepmind/formal-conjectures/blob/b95b16ced8e2afdb809f0f4ce26f54d78ed680e5/FormalConjectures/ErdosProblems/155.lean (software statement under Apache License 2.0).
- Erdős Problems database, `data/problems.yaml` at commit `602f474596d89c7b6cf731f7ad9b5e893871d406`, https://github.com/teorth/erdosproblems/blob/602f474596d89c7b6cf731f7ad9b5e893871d406/data/problems.yaml, entry 155 (status record only).
