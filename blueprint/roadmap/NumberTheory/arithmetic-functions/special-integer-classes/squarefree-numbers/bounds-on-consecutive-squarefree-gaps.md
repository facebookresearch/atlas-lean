# Erdős Problem 208 (gaps between consecutive squarefree numbers)

Let $s_1<s_2<\cdots$ be the squarefree numbers. (i) Is it true that for every $\varepsilon>0$ there is $C_\varepsilon$ with $s_{n+1}-s_n\le C_\varepsilon s_n^\varepsilon$ for all large $n$? (ii) Is it true that $s_{n+1}-s_n\le(1+o(1))\frac{\pi^2}{6}\frac{\log s_n}{\log\log s_n}$?

## Literature status

**Open (source-reported).** Checked 2026-12-02. The pinned formal-conjectures file categorizes the main statements as open research questions, and the pinned Erdős Problems database lists it as open. This label records those sources' reports; no resolution is asserted.

## Depends on

Only the standard notions stated above are used.

## Proof depends on

No resolution of the question is assumed.

## Expansion

The page states both parts. The weaker bound $s_{n+1}-s_n\ll\log s_n$ is a separate statement.

An expansion should give the two questions separate statements sharing the same squarefree enumeration, without treating either bound as proved.

## Sources

- T. F. Bloom, Erdős Problems, Problem #208, https://www.erdosproblems.com/208.
- The Formal Conjectures Authors, formal-conjectures, `FormalConjectures/ErdosProblems/208.lean` at commit `b95b16ced8e2afdb809f0f4ce26f54d78ed680e5`, declarations `Erdos208.erdos_208.parts.i`, `Erdos208.erdos_208.parts.ii`, https://github.com/google-deepmind/formal-conjectures/blob/b95b16ced8e2afdb809f0f4ce26f54d78ed680e5/FormalConjectures/ErdosProblems/208.lean (software statement under Apache License 2.0).
- Erdős Problems database, `data/problems.yaml` at commit `602f474596d89c7b6cf731f7ad9b5e893871d406`, https://github.com/teorth/erdosproblems/blob/602f474596d89c7b6cf731f7ad9b5e893871d406/data/problems.yaml, entry 208 (status record only).
