# Erdős Problem 10 (primes plus a bounded number of powers of two)

Is there an integer $k$ such that every sufficiently large integer is the sum of a prime and at most $k$ powers of $2$ (allowing $2^0=1$ and repeated powers)?

## Literature status

**Open (source-reported).** Checked 2026-12-01. The pinned formal-conjectures file categorizes the main statement as an open research question, and the pinned Erdős Problems database lists it as open. This label records those sources' reports; no resolution is asserted.

## Depends on

Only the standard notions stated above are used.

## Proof depends on

No resolution of the question is assumed.

## Expansion

Allowing repeated powers does not change the question, since $2^a+2^a=2^{a+1}$ lets any such sum be rewritten with at most as many distinct powers. Lower-density versions (all but a proportion $\varepsilon$ of integers, with $k$ depending on $\varepsilon$), the versions with $3$ powers for odd and $4$ powers for even integers, and individual exceptions are separate statements and would need pages of their own.

## Sources

- T. F. Bloom, Erdős Problems, Problem #10, https://www.erdosproblems.com/10.
- The Formal Conjectures Authors, formal-conjectures, `FormalConjectures/ErdosProblems/10.lean` at commit `b95b16ced8e2afdb809f0f4ce26f54d78ed680e5`, declaration `Erdos10.erdos_10`, https://github.com/google-deepmind/formal-conjectures/blob/b95b16ced8e2afdb809f0f4ce26f54d78ed680e5/FormalConjectures/ErdosProblems/10.lean (software statement under Apache License 2.0).
- Erdős Problems database, `data/problems.yaml` at commit `602f474596d89c7b6cf731f7ad9b5e893871d406`, https://github.com/teorth/erdosproblems/blob/602f474596d89c7b6cf731f7ad9b5e893871d406/data/problems.yaml, entry 10 (status record only).
