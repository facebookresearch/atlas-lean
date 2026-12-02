# Erdős Problem 28 (unbounded representation counts for additive bases of order two)

Let $A$ be a set of natural numbers such that every sufficiently large integer is a sum $a+b$ with $a,b\in A$. Is the ordered representation count $r_A(n)=\#\{(a,b)\in A\times A: a+b=n\}$ necessarily unbounded, that is, $\limsup_{n\to\infty} r_A(n)=\infty$?

## Literature status

**Open (source-reported).** Checked 2026-12-01. The pinned formal-conjectures file categorizes the main statement as an open research question, and the pinned Erdős Problems database lists it as open. This label records those sources' reports; no resolution is asserted.

## Depends on

- [Ordered representation count](ordered-representation-count.md)

## Proof depends on

No resolution of the question is assumed.

## Expansion

Whether $0$ may belong to $A$ does not matter. If $A$ contains $0$, the shifted set $A+1$ consists of positive integers, $(A+1)+(A+1)=(A+A)+2$ again contains every large integer, and $r_{A+1}(n+2)=r_A(n)$ for every $n$, via $(a,b)\mapsto(a+1,b+1)$. Stronger forms, a positive limit superior of $r_A(n)/\log n$, or the growth hypothesis $|A\cap[1,N]|\gg N^{1/2}$ in place of the basis hypothesis, are separate statements and would need pages of their own.

## Sources

- T. F. Bloom, Erdős Problems, Problem #28, https://www.erdosproblems.com/28.
- The Formal Conjectures Authors, formal-conjectures, `FormalConjectures/ErdosProblems/28.lean` at commit `b95b16ced8e2afdb809f0f4ce26f54d78ed680e5`, declaration `Erdos28.erdos_28`, https://github.com/google-deepmind/formal-conjectures/blob/b95b16ced8e2afdb809f0f4ce26f54d78ed680e5/FormalConjectures/ErdosProblems/28.lean (software statement under Apache License 2.0).
- Erdős Problems database, `data/problems.yaml` at commit `602f474596d89c7b6cf731f7ad9b5e893871d406`, https://github.com/teorth/erdosproblems/blob/602f474596d89c7b6cf731f7ad9b5e893871d406/data/problems.yaml, entry 28 (status record only).
