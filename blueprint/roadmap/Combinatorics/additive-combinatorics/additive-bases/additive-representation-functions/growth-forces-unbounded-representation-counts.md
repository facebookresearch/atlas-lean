# Erdős Problem 40 (functions g for which growth forces unbounded representation counts)

For which functions $g:\mathbb N\to\mathbb R$ with $g(N)\to\infty$ is the following true: every set $A$ of natural numbers with $|A\cap\{1,\dots,N\}|\ge c\,N^{1/2}/g(N)$ for some $c>0$ and all large $N$ has $\limsup_{n\to\infty} r_A(n)=\infty$, where $r_A(n)$ is the number of ordered pairs $(a,b)\in A\times A$ with $a+b=n$?

## Literature status

**Open (source-reported).** Checked 2026-12-02. The pinned formal-conjectures file categorizes the main statement as an open research question asking for a value or description, and the pinned Erdős Problems database lists it as open. This label records those sources' reports; no resolution is asserted.

## Depends on

- [Ordered representation count](ordered-representation-count.md)

## Proof depends on

No resolution of the question is assumed.

## Expansion

The question asks for a classification of these functions; the source does not prescribe the form the classification must take. The growth hypothesis allows the implied constant $c$ to depend on $A$.

## Sources

- T. F. Bloom, Erdős Problems, Problem #40, https://www.erdosproblems.com/40.
- The Formal Conjectures Authors, formal-conjectures, `FormalConjectures/ErdosProblems/40.lean` at commit `b95b16ced8e2afdb809f0f4ce26f54d78ed680e5`, declaration `Erdos40.erdos_40`, https://github.com/google-deepmind/formal-conjectures/blob/b95b16ced8e2afdb809f0f4ce26f54d78ed680e5/FormalConjectures/ErdosProblems/40.lean (software statement under Apache License 2.0).
- Erdős Problems database, `data/problems.yaml` at commit `602f474596d89c7b6cf731f7ad9b5e893871d406`, https://github.com/teorth/erdosproblems/blob/602f474596d89c7b6cf731f7ad9b5e893871d406/data/problems.yaml, entry 40 (status record only).
