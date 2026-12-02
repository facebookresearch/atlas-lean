# Erdős Problem 85 (monotonicity of the minimum-degree threshold for four-cycles)

For $n\ge4$ let $f(n)$ be the least integer such that every graph on $n$ vertices with minimum degree at least $f(n)$ contains a $C_4$. Is it true that $f(n+1)\ge f(n)$ for all large $n$?

## Literature status

**Open (source-reported).** Checked 2026-12-02. The pinned formal-conjectures file categorizes the main statement as an open research question, and the pinned Erdős Problems database lists it as open. This label records those sources' reports; no resolution is asserted.

## Depends on

- [Minimum degree of a finite graph](../../graph-ramsey-theory/ramsey-graphs-for-the-triangle/has-min-degree.md)

## Proof depends on

No resolution of the question is assumed.

## Expansion

The copy of $C_4$ need not be induced. Bounds for $f(n)$ and its relation to Ramsey numbers are separate statements.

## Sources

- T. F. Bloom, Erdős Problems, Problem #85, https://www.erdosproblems.com/85.
- The Formal Conjectures Authors, formal-conjectures, `FormalConjectures/ErdosProblems/85.lean` at commit `b95b16ced8e2afdb809f0f4ce26f54d78ed680e5`, declaration `Erdos85.erdos_85`, https://github.com/google-deepmind/formal-conjectures/blob/b95b16ced8e2afdb809f0f4ce26f54d78ed680e5/FormalConjectures/ErdosProblems/85.lean (software statement under Apache License 2.0).
- Erdős Problems database, `data/problems.yaml` at commit `602f474596d89c7b6cf731f7ad9b5e893871d406`, https://github.com/teorth/erdosproblems/blob/602f474596d89c7b6cf731f7ad9b5e893871d406/data/problems.yaml, entry 85 (status record only).
