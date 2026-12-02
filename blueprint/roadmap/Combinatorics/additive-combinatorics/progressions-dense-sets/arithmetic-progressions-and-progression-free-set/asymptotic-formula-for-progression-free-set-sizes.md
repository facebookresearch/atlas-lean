# Erdős Problem 142 (asymptotic formula for the largest progression-free sets)

For natural numbers $k$ and $N$, let $r_k(N)$ be the largest size of a subset of $\{1,\dots,N\}$ containing no non-trivial $k$-term arithmetic progression, where a progression $a,a+d,\dots,a+(k-1)d$ is non-trivial when $k\ge2$ and $d\ne0$. Prove an asymptotic formula for $r_k(N)$, that is, a formula $f_k(N)$ with $r_k(N)/f_k(N)\to1$ as $N\to\infty$.

## Literature status

**Open (source-reported).** Checked 2026-12-02. The pinned formal-conjectures file categorizes the main statement as an open research question asking for a value or description, and the pinned Erdős Problems database lists it as open. This label records those sources' reports; no resolution is asserted.

## Depends on

- [Largest size of a progression-free subset of $\{1, \dots, N\}$](max-card.md)

## Proof depends on

No resolution of the question is assumed.

## Expansion

The source does not prescribe the form the formula must take. Determining only the order of magnitude of $r_k(N)$, and bounds of the form $o_k(N/\log N)$, are separate statements and would need pages of their own.

## Sources

- T. F. Bloom, Erdős Problems, Problem #142, https://www.erdosproblems.com/142.
- The Formal Conjectures Authors, formal-conjectures, `FormalConjectures/ErdosProblems/142.lean` at commit `b95b16ced8e2afdb809f0f4ce26f54d78ed680e5`, declaration `Erdos142.erdos_142`, https://github.com/google-deepmind/formal-conjectures/blob/b95b16ced8e2afdb809f0f4ce26f54d78ed680e5/FormalConjectures/ErdosProblems/142.lean (software statement under Apache License 2.0).
- Erdős Problems database, `data/problems.yaml` at commit `602f474596d89c7b6cf731f7ad9b5e893871d406`, https://github.com/teorth/erdosproblems/blob/602f474596d89c7b6cf731f7ad9b5e893871d406/data/problems.yaml, entry 142 (status record only).
