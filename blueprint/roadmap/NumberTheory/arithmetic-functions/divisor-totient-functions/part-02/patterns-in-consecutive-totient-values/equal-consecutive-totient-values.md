# Erdős Problem 1003 (equal consecutive totient values)

Are there infinitely many natural numbers $n$ with $\varphi(n)=\varphi(n+1)$, where $\varphi$ is Euler's totient function?

## Literature status

**Open (source-reported).** Checked 2026-12-01. The pinned formal-conjectures file categorizes the main statement as an open research question, and the pinned Erdős Problems database lists it as open. This label records those sources' reports; no resolution is asserted. Bounds on the number of solutions do not by themselves settle this infinitude question.

## Depends on

- [Euler's totient function](../../euler-totient.md)

## Proof depends on

No resolution of the question is assumed.

## Expansion

Separate the definition of the solution set from the proposition that this set is infinite. Whether $n=0$ is admitted does not matter, since $\varphi(0)=0\ne1=\varphi(1)$. The generalization to runs $\varphi(n)=\varphi(n+1)=\cdots=\varphi(n+k)$ and bounds on the number of solutions up to $x$ are separate statements and would need pages of their own.

## Sources

- P. Erdős, Some problems and results in number theory, in Number theory and combinatorics. Japan 1984 (Tokyo, Okayama and Kyoto, 1984), 1985, pp. 65–87, specifically §I.1, p. 67, https://www.renyi.hu/~p_erdos/1985-32.pdf.
- T. F. Bloom, Erdős Problems, Problem #1003, https://www.erdosproblems.com/1003.
- The Formal Conjectures Authors, formal-conjectures, `FormalConjectures/ErdosProblems/1003.lean` at commit `b95b16ced8e2afdb809f0f4ce26f54d78ed680e5`, declaration `Erdos1003.erdos_1003`, https://github.com/google-deepmind/formal-conjectures/blob/b95b16ced8e2afdb809f0f4ce26f54d78ed680e5/FormalConjectures/ErdosProblems/1003.lean (software statement under Apache License 2.0).
- Erdős Problems database, `data/problems.yaml` at commit `602f474596d89c7b6cf731f7ad9b5e893871d406`, https://github.com/teorth/erdosproblems/blob/602f474596d89c7b6cf731f7ad9b5e893871d406/data/problems.yaml, entry 1003 (status record only).
