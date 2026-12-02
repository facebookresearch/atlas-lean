# Erdős Problem 102 (rich lines force a line with many points)

Fix $c>0$. Consider sets of $n$ points in the plane for which at least $cn^2$ lines each pass through four or more of the points, and let $h_c(n)$ be the smallest possible value, over such sets, of the largest number of the points on a single line. Does $h_c(n)\to\infty$ for each fixed $c>0$?

## Literature status

**Open (source-reported).** Checked 2026-12-02. The pinned formal-conjectures file categorizes the main statement as an open research question, and the pinned Erdős Problems database lists it as open. This label records those sources' reports; no resolution is asserted.

## Depends on

- [$k$-rich lines of a planar point set](rich-lines.md)

## Proof depends on

No resolution of the question is assumed.

## Expansion

If no such configuration of $n$ points exists, $h_c(n)$ is taken to be infinite. This page covers only the yes/no part of the problem; estimating $h_c(n)$ is a broader question.

## Sources

- T. F. Bloom, Erdős Problems, Problem #102, https://www.erdosproblems.com/102.
- The Formal Conjectures Authors, formal-conjectures, `FormalConjectures/ErdosProblems/102.lean` at commit `b95b16ced8e2afdb809f0f4ce26f54d78ed680e5`, declaration `Erdos102.erdos_102`, https://github.com/google-deepmind/formal-conjectures/blob/b95b16ced8e2afdb809f0f4ce26f54d78ed680e5/FormalConjectures/ErdosProblems/102.lean (software statement under Apache License 2.0).
- Erdős Problems database, `data/problems.yaml` at commit `602f474596d89c7b6cf731f7ad9b5e893871d406`, https://github.com/teorth/erdosproblems/blob/602f474596d89c7b6cf731f7ad9b5e893871d406/data/problems.yaml, entry 102 (status record only).
