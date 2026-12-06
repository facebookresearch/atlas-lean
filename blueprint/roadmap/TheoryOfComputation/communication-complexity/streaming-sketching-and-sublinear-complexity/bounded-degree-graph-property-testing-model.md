# Bounded-degree graph property testing model

In the bounded-degree graph testing model with degree bound $d \ge 1$, a tester queries the $i$-th neighbor of a vertex and distinguishes graphs having property $\mathcal{P}$ from graphs requiring more than $\varepsilon d n$ incidence-list modifications.

## Definition

Fix an integer degree bound $d \ge 1$ and let $\mathcal{G}_{n, d}$ denote the set of simple undirected graphs on vertex set $[n] = \{1, \dots, n\}$ of maximum degree at most $d$, represented by incidence lists $g : [n] \times [d] \to [n] \cup \{\bot\}$ where $g(v, i)$ returns the $i$-th neighbor of $v$ (or $\bot$ if $\deg(v) < i$). Let $\mathcal{P} \subseteq \bigcup_{n \ge 1} \mathcal{G}_{n, d}$ be a graph property (closed under vertex relabeling, as in the dense graph property testing model).

For $\varepsilon \in (0, 1)$, a graph $G \in \mathcal{G}_{n, d}$ is *$\varepsilon$-far* from $\mathcal{P}$ in the bounded-degree model if every graph $G' \in \mathcal{G}_{n, d} \cap \mathcal{P}$ differs from $G$ on more than $\varepsilon d n$ incidence-list entries (requiring at least $\varepsilon d n / 2$ edge additions or deletions, where distance is measured in the incidence-list representation). A *$(q, \varepsilon)$-tester* for $\mathcal{P}$ is a randomized oracle algorithm making at most $q(n, \varepsilon, d)$ incidence-list queries that accepts every $G \in \mathcal{P}$ with probability at least $2/3$ and rejects every $G$ that is $\varepsilon$-far from $\mathcal{P}$ with probability at least $2/3$.

## Depends on

- [Property testing in the dense graph model](../../../ComputerScience/randomized-algorithms/property-testing-of-graphs-and-functions/dense-graph-property-testing-model.md)

## Proof depends on

- [Property testing in the dense graph model](../../../ComputerScience/randomized-algorithms/property-testing-of-graphs-and-functions/dense-graph-property-testing-model.md)

## Sources

- O. Goldreich and D. Ron, "Property testing in bounded degree graphs", *Algorithmica* 32(2):302–343, 2002, Section 2, [https://doi.org/10.1007/s00453-001-0078-7](https://doi.org/10.1007/s00453-001-0078-7).
- O. Goldreich, *Introduction to Property Testing*, Cambridge University Press, 2017, Chapter 9, Section 9.1, [https://doi.org/10.1017/9781108135252](https://doi.org/10.1017/9781108135252).
