# Erdős Problem 241 (largest sets with distinct triple sums)

Let $f(N)$ be the largest size of a set $A\subseteq\{1,\dots,N\}$ such that sums $a+b+c$ of three elements of $A$ are distinct except when the summands are the same up to order. Is $f(N)\sim N^{1/3}$?

## Literature status

**Open (source-reported).** Checked 2026-12-02. The pinned formal-conjectures file categorizes the main statement as an open research question, and the pinned Erdős Problems database lists it as open. This label records those sources' reports; no resolution is asserted.

## Depends on

- [$B_h$-set](is-bh-set.md)
- [Maximum size of a $B_h$-set in $\{1, \dots, n\}$](../constructions-of-thick-b-h-sets/bh-max-card.md)

## Proof depends on

No resolution of the question is assumed.

## Expansion

Summands may repeat.

An expansion should reuse the triple-sum and extremal-size definitions and keep the sharp asymptotic question separate from one-sided bounds.

## Related results

- [Eventual bounds for $R_h(n)$ and $R_h^{-1}(k)$](../constructions-of-thick-b-h-sets/bh-max-card-bh-min-length-bounds-eventua.md)

## Sources

- T. F. Bloom, Erdős Problems, Problem #241, https://www.erdosproblems.com/241.
- The Formal Conjectures Authors, formal-conjectures, `FormalConjectures/ErdosProblems/241.lean` at commit `b95b16ced8e2afdb809f0f4ce26f54d78ed680e5`, declaration `Erdos241.erdos_241`, https://github.com/google-deepmind/formal-conjectures/blob/b95b16ced8e2afdb809f0f4ce26f54d78ed680e5/FormalConjectures/ErdosProblems/241.lean (software statement under Apache License 2.0).
- Erdős Problems database, `data/problems.yaml` at commit `602f474596d89c7b6cf731f7ad9b5e893871d406`, https://github.com/teorth/erdosproblems/blob/602f474596d89c7b6cf731f7ad9b5e893871d406/data/problems.yaml, entry 241 (status record only).
