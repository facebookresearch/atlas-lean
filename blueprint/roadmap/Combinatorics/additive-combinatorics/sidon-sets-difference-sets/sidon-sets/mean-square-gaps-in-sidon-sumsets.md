# Erdős Problem 153 (gaps in the sumset of a Sidon set)

For a nonempty finite Sidon set $A$ of natural numbers, write its sumset as $A+A=\{s_1<\dots<s_t\}$ and put $Q(A)=\frac1t\sum_{i=1}^{t-1}(s_{i+1}-s_i)^2$. For $n\ge1$, let $f(n)$ be the infimum of $Q(A)$ over Sidon sets $A$ with $n$ elements. Does $f(n)\to\infty$ as $n\to\infty$?

## Literature status

**Open (source-reported).** Checked 2026-12-02. The pinned formal-conjectures file categorizes the main statement as an open research question, and the pinned Erdős Problems database lists it as open. This label records those sources' reports; no resolution is asserted.

## Depends on

- [Finite Sidon sets of natural numbers](is-sidon-2.md)
- [Sumset of a finite set of natural numbers](sumset.md)

## Proof depends on

No resolution of the question is assumed.

## Expansion

Asking that $Q(A)\to\infty$ as $|A|\to\infty$ is the same as asking that $f(n)\to\infty$.

An expansion should reuse the Sidon and sumset definitions, then separate the gap statistic, its infimum and the divergence question.

## Sources

- T. F. Bloom, Erdős Problems, Problem #153, https://www.erdosproblems.com/153.
- The Formal Conjectures Authors, formal-conjectures, `FormalConjectures/ErdosProblems/153.lean` at commit `b95b16ced8e2afdb809f0f4ce26f54d78ed680e5`, declaration `Erdos153.erdos_153`, https://github.com/google-deepmind/formal-conjectures/blob/b95b16ced8e2afdb809f0f4ce26f54d78ed680e5/FormalConjectures/ErdosProblems/153.lean (software statement under Apache License 2.0).
- Erdős Problems database, `data/problems.yaml` at commit `602f474596d89c7b6cf731f7ad9b5e893871d406`, https://github.com/teorth/erdosproblems/blob/602f474596d89c7b6cf731f7ad9b5e893871d406/data/problems.yaml, entry 153 (status record only).
