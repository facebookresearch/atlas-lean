# Erdős Problem 25 (logarithmic density of integers avoiding size-dependent residue classes)

Let $1\le n_1<n_2<\cdots$ be integers and, for each $i$, let $a_i$ be an integer. Let $A$ be the set of natural numbers $m$ such that, for every $i$, either $m<n_i$ or $m\not\equiv a_i\pmod{n_i}$. Must $A$ have a logarithmic density?

## Literature status

**Open (source-reported).** Checked 2026-12-01. The pinned formal-conjectures file categorizes the main statement as an open research question, and the pinned Erdős Problems database lists it as open. This label records those sources' reports; no resolution is asserted.

## Depends on

- [Logarithmic density](has-log-density.md)

## Proof depends on

No resolution of the question is assumed.

## Expansion

The question is whether the limit defining the logarithmic density exists for every such choice of $(n_i)$ and $(a_i)$. Adding or removing the single number $0$ changes no logarithmic density. For a finite list of moduli the set $A$ is eventually periodic, so the content of the question is in infinite sequences.

## Sources

- T. F. Bloom, Erdős Problems, Problem #25, https://www.erdosproblems.com/25.
- The Formal Conjectures Authors, formal-conjectures, `FormalConjectures/ErdosProblems/25.lean` at commit `b95b16ced8e2afdb809f0f4ce26f54d78ed680e5`, declaration `Erdos25.erdos_25`, https://github.com/google-deepmind/formal-conjectures/blob/b95b16ced8e2afdb809f0f4ce26f54d78ed680e5/FormalConjectures/ErdosProblems/25.lean (software statement under Apache License 2.0).
- Erdős Problems database, `data/problems.yaml` at commit `602f474596d89c7b6cf731f7ad9b5e893871d406`, https://github.com/teorth/erdosproblems/blob/602f474596d89c7b6cf731f7ad9b5e893871d406/data/problems.yaml, entry 25 (status record only).
