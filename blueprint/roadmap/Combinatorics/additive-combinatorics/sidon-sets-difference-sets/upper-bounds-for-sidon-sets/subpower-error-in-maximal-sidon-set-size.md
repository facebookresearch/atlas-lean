# Erdős Problem 30 (largest Sidon sets up to N within N to the epsilon of the square root)

Let $F(N)$ be the largest size of a Sidon subset of $\{1,\dots,N\}$. Is it true that for every real $\varepsilon>0$ we have $F(N)=\sqrt N+O_\varepsilon(N^\varepsilon)$, that is, $|F(N)-\sqrt N|\le C_\varepsilon N^\varepsilon$ for some $C_\varepsilon$ and all large $N$?

## Literature status

**Open (source-reported).** Checked 2026-12-01. The pinned formal-conjectures file categorizes the main statement as an open research question, and the pinned Erdős Problems database lists it as open. This label records those sources' reports; no resolution is asserted.

## Depends on

- [Largest Sidon subset of $\{1, \dots, N\}$](max-sidon-subset-size.md)

## Proof depends on

No resolution of the question is assumed.

## Expansion

The error term is two-sided. The stronger form $F(N)=\sqrt N+O(1)$, upper bounds of the form $\sqrt N+cN^{1/4}+O(1)$ with explicit constants $c$, and lower bounds of the form $(1-o(1))\sqrt N$ are separate statements and would need pages of their own.

## Sources

- T. F. Bloom, Erdős Problems, Problem #30, https://www.erdosproblems.com/30.
- The Formal Conjectures Authors, formal-conjectures, `FormalConjectures/ErdosProblems/30.lean` at commit `b95b16ced8e2afdb809f0f4ce26f54d78ed680e5`, declaration `Erdos30.erdos_30`, https://github.com/google-deepmind/formal-conjectures/blob/b95b16ced8e2afdb809f0f4ce26f54d78ed680e5/FormalConjectures/ErdosProblems/30.lean (software statement under Apache License 2.0).
- Erdős Problems database, `data/problems.yaml` at commit `602f474596d89c7b6cf731f7ad9b5e893871d406`, https://github.com/teorth/erdosproblems/blob/602f474596d89c7b6cf731f7ad9b5e893871d406/data/problems.yaml, entry 30 (status record only).
