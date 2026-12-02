# Erdős Problem 101 (lines with four points when no five are collinear)

Given $n$ points in $\mathbb R^2$ with no five on a line, is the number of lines containing four of the points $o(n^2)$, that is, is the maximum of this number over such configurations $o(n^2)$?

## Literature status

**Open (source-reported).** Checked 2026-12-02. The pinned formal-conjectures file categorizes the main statement as an open research question, and the pinned Erdős Problems database lists it as open. This label records those sources' reports; no resolution is asserted.

## Depends on

- [$k$-rich lines of a planar point set](rich-lines.md)
- [Sets with no $n$ collinear points](../../part-01/convex-and-general-position-of-point-sets/non-collinear-for.md)

## Proof depends on

No resolution of the question is assumed.

## Expansion

Since no five points are collinear, a line contains four of the points exactly when it contains exactly four.

## Sources

- T. F. Bloom, Erdős Problems, Problem #101, https://www.erdosproblems.com/101.
- The Formal Conjectures Authors, formal-conjectures, `FormalConjectures/ErdosProblems/101.lean` at commit `b95b16ced8e2afdb809f0f4ce26f54d78ed680e5`, declaration `Erdos101.erdos_101`, https://github.com/google-deepmind/formal-conjectures/blob/b95b16ced8e2afdb809f0f4ce26f54d78ed680e5/FormalConjectures/ErdosProblems/101.lean (software statement under Apache License 2.0).
- Erdős Problems database, `data/problems.yaml` at commit `602f474596d89c7b6cf731f7ad9b5e893871d406`, https://github.com/teorth/erdosproblems/blob/602f474596d89c7b6cf731f7ad9b5e893871d406/data/problems.yaml, entry 101 (status record only).
