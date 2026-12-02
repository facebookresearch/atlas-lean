# Erdős Problem 44 (extending a Sidon set to near-optimal size)

Take $N\ge1$ and a Sidon set $A\subseteq\{1,\dots,N\}$. Given any $\varepsilon>0$, must there exist an integer $M>N$ and a set $B\subseteq\{N+1,\dots,M\}$ such that $A\cup B$ is again a Sidon set with at least $(1-\varepsilon)M^{1/2}$ elements?

## Literature status

**Open (source-reported).** Checked 2026-12-02. The pinned formal-conjectures file categorizes the main statement as an open research question, and the pinned Erdős Problems database lists it as open. This label records those sources' reports; no resolution is asserted.

## Depends on

- [Sidon set](is-sidon.md)

## Proof depends on

No resolution of the question is assumed.

## Expansion

Here $M$ and $B$ may depend on $N$, $A$ and $\varepsilon$. The page reads $M>N$, as the formal statement does. The statement includes the case $A=\emptyset$, in which it asks for a Sidon set inside $\{N+1,\dots,M\}$ of size at least $(1-\varepsilon)M^{1/2}$.

## Sources

- T. F. Bloom, Erdős Problems, Problem #44, https://www.erdosproblems.com/44.
- The Formal Conjectures Authors, formal-conjectures, `FormalConjectures/ErdosProblems/44.lean` at commit `b95b16ced8e2afdb809f0f4ce26f54d78ed680e5`, declaration `Erdos44.erdos_44`, https://github.com/google-deepmind/formal-conjectures/blob/b95b16ced8e2afdb809f0f4ce26f54d78ed680e5/FormalConjectures/ErdosProblems/44.lean (software statement under Apache License 2.0).
- Erdős Problems database, `data/problems.yaml` at commit `602f474596d89c7b6cf731f7ad9b5e893871d406`, https://github.com/teorth/erdosproblems/blob/602f474596d89c7b6cf731f7ad9b5e893871d406/data/problems.yaml, entry 44 (status record only).
