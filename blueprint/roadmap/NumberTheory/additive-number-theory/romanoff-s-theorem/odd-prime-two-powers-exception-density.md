# Erdős Problem 9 (odd numbers not a prime plus two powers of two)

Let $A$ be the set of odd positive integers that cannot be written as $p+2^k+2^l$ with $p$ prime and integers $k,l\ge0$. Does $A$ have positive upper density, that is, is $\limsup_{N\to\infty}|A\cap[1,N]|/N>0$?

## Literature status

**Open (source-reported).** Checked 2026-12-01. The pinned formal-conjectures file categorizes the main statement as an open research question, and the pinned Erdős Problems database lists it as open. This label records those sources' reports; no resolution is asserted.

## Depends on

- [Upper density](../natural-and-logarithmic-density/upper-density.md)

## Proof depends on

No resolution of the question is assumed.

## Expansion

The exponents may coincide and may be $0$, so $2^k+2^l$ ranges over all sums of two powers of two, not necessarily distinct. Counting from $0$ or from $1$ does not change the upper density. Whether $A$ is infinite is a separate statement; an infinite set can have upper density $0$, so it would not settle this question. Lower bounds on $|A\cap[1,N]|$ of size $o(N)$ would not settle it either.

## Sources

- T. F. Bloom, Erdős Problems, Problem #9, https://www.erdosproblems.com/9.
- The Formal Conjectures Authors, formal-conjectures, `FormalConjectures/ErdosProblems/9.lean` at commit `b95b16ced8e2afdb809f0f4ce26f54d78ed680e5`, declaration `Erdos9.erdos_9`, https://github.com/google-deepmind/formal-conjectures/blob/b95b16ced8e2afdb809f0f4ce26f54d78ed680e5/FormalConjectures/ErdosProblems/9.lean (software statement under Apache License 2.0).
- Erdős Problems database, `data/problems.yaml` at commit `602f474596d89c7b6cf731f7ad9b5e893871d406`, https://github.com/teorth/erdosproblems/blob/602f474596d89c7b6cf731f7ad9b5e893871d406/data/problems.yaml, entry 9 (status record only).
