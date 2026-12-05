# Erdős Problem 249 (irrationality of the sum of φ(n)/2^n)

Is the real number $\sum_{n \ge 1} \varphi(n)/2^n$ irrational? Here $\varphi(n)$ is Euler's totient of $n$.

## Literature status

**Open (source-reported).** Checked 2026-12-01. The pinned formal-conjectures file categorizes the statement as an open research question, and the pinned Erdős Problems database lists it as open. This label records those sources' reports; no resolution is asserted.

## Depends on

- [Euler's totient function](../../../arithmetic-functions/divisor-totient-functions/euler-totient.md)

## Proof depends on

No resolution of the question is assumed.

## Expansion

Separate the definition of the real series, its convergence, and the proposition that its value is irrational. The sum may equally start at $n=0$, since $\varphi(0)=0$. Link the relevant definitions and convergence facts, reusing existing pages where available. Keep the question distinct from any claimed resolution.

## Sources

- P. Erdős, On the irrationality of certain series: problems and results, in New advances in transcendence theory (Durham, 1986), 1988, pp. 102–109, specifically p. 102, https://www.renyi.hu/~p_erdos/1988-22.pdf.
- T. F. Bloom, Erdős Problems, Problem #249, https://www.erdosproblems.com/249.
- The Formal Conjectures Authors, formal-conjectures, `FormalConjectures/ErdosProblems/249.lean` at commit `b95b16ced8e2afdb809f0f4ce26f54d78ed680e5`, declaration `Erdos249.erdos_249`, https://github.com/google-deepmind/formal-conjectures/blob/b95b16ced8e2afdb809f0f4ce26f54d78ed680e5/FormalConjectures/ErdosProblems/249.lean (software statement under Apache License 2.0).
- Erdős Problems database, `data/problems.yaml` at commit `602f474596d89c7b6cf731f7ad9b5e893871d406`, https://github.com/teorth/erdosproblems/blob/602f474596d89c7b6cf731f7ad9b5e893871d406/data/problems.yaml, entry 249 (status record only).
