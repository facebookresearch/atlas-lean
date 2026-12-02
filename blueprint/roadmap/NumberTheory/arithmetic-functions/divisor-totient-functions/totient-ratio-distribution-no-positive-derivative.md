# Erdős Problem 50 (no positive derivative of the totient-ratio distribution function)

Let $f:[0,1]\to\mathbb R$ be such that for every $c\in[0,1]$ the set $\{n\in\mathbb N:\varphi(n)<cn\}$ has natural density $f(c)$, where $\varphi$ is Euler's totient function. Is it true that there is no $x\in[0,1]$ at which $f$ has a positive derivative (taken within $[0,1]$)?

## Literature status

**Open (source-reported).** Checked 2026-12-02. The pinned formal-conjectures file categorizes the main statement as an open research question, and the pinned Erdős Problems database lists it as open. This label records those sources' reports; no resolution is asserted.

## Depends on

- [Euler's totient function](euler-totient.md)
- [Density of a set](../../additive-number-theory/natural-and-logarithmic-density/has-density.md)

## Proof depends on

No resolution of the question is assumed.

## Expansion

The inequality $\varphi(n)<cn$ is strict. Derivatives at the endpoints $0$ and $1$ are one-sided, taken within $[0,1]$. Whether these densities exist, and other regularity properties of $f$, are separate statements and would need pages of their own.

## Sources

- T. F. Bloom, Erdős Problems, Problem #50, https://www.erdosproblems.com/50.
- The Formal Conjectures Authors, formal-conjectures, `FormalConjectures/ErdosProblems/50.lean` at commit `b95b16ced8e2afdb809f0f4ce26f54d78ed680e5`, declaration `Erdos50.erdos_50`, https://github.com/google-deepmind/formal-conjectures/blob/b95b16ced8e2afdb809f0f4ce26f54d78ed680e5/FormalConjectures/ErdosProblems/50.lean (software statement under Apache License 2.0).
- Erdős Problems database, `data/problems.yaml` at commit `602f474596d89c7b6cf731f7ad9b5e893871d406`, https://github.com/teorth/erdosproblems/blob/602f474596d89c7b6cf731f7ad9b5e893871d406/data/problems.yaml, entry 50 (status record only).
