# Erdős Problem 87 (Ramsey numbers of graphs of given chromatic number)

(i) Let $0<\varepsilon<1$. Is it true that for all large $k$, every finite graph $G$ with chromatic number $k$ satisfies $R(G)>(1-\varepsilon)^kR(k)$? (ii) Is there $c>0$ such that for all large $k$, every finite graph $G$ with chromatic number $k$ satisfies $R(G)>c\,R(k)$? Here $R(G)$ is the least $n$ such that every red/blue colouring of the edges of $K_n$ contains a monochromatic copy of $G$, and $R(k)=R(K_k)$.

## Literature status

**Open (source-reported).** Checked 2026-12-02. The pinned formal-conjectures file categorizes both main statements as open research questions, and the pinned Erdős Problems database lists it as open. This label records those sources' reports; no resolution is asserted.

## Depends on

- [Diagonal Ramsey number of a graph](diagonal-graph-ramsey.md)
- [Classical Ramsey numbers](graph-ramsey.md)
- [Chromatic cardinal of a graph](../../graph-coloring/part-01/color-critical-graphs/chromatic-cardinal-of-a-graph.md)

## Proof depends on

No resolution of the question is assumed.

## Expansion

Part (ii) is the stronger question. Part (i) is stated for $0<\varepsilon<1$, following the formal statement.

## Sources

- T. F. Bloom, Erdős Problems, Problem #87, https://www.erdosproblems.com/87.
- The Formal Conjectures Authors, formal-conjectures, `FormalConjectures/ErdosProblems/87.lean` at commit `b95b16ced8e2afdb809f0f4ce26f54d78ed680e5`, declarations `Erdos87.erdos_87.parts.i`, `Erdos87.erdos_87.parts.ii`, https://github.com/google-deepmind/formal-conjectures/blob/b95b16ced8e2afdb809f0f4ce26f54d78ed680e5/FormalConjectures/ErdosProblems/87.lean (software statement under Apache License 2.0).
- Erdős Problems database, `data/problems.yaml` at commit `602f474596d89c7b6cf731f7ad9b5e893871d406`, https://github.com/teorth/erdosproblems/blob/602f474596d89c7b6cf731f7ad9b5e893871d406/data/problems.yaml, entry 87 (status record only).
