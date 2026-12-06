# Square-root query lower bound for bounded-degree bipartiteness testing

In the bounded-degree graph model with degree bound $d \ge 3$, testing bipartiteness requires $\Omega(\sqrt{n})$ incidence-list queries for constant $\varepsilon$, in sharp contrast to constant-query testability in the dense graph model.

## Statement

Fix an integer degree bound $d \ge 3$. There exist constants $\varepsilon_0 \in (0, 1/2)$ and $c > 0$ such that for all sufficiently large $n$, every (possibly adaptive, two-sided error) bounded-degree property tester with proximity parameter $\varepsilon \in (0, \varepsilon_0]$ for bipartiteness requires at least $c \sqrt{n}$ incidence-list queries.

## Proof

Construct two distributions $\mathcal{D}_1$ and $\mathcal{D}_2$ over $3$-regular graphs on $n$ vertices (for even $n$): $\mathcal{D}_1$ takes a random Hamiltonian cycle together with a uniformly random perfect matching restricted to pairs of vertices at odd distance along the cycle (every graph in $\mathcal{D}_1$ is bipartite); $\mathcal{D}_2$ takes a random Hamiltonian cycle together with an unrestricted uniformly random perfect matching (a graph from $\mathcal{D}_2$ is $\varepsilon_0$-far from bipartite with probability $1 - o(1)$ by counting balanced cuts). Any adaptive algorithm making $q = o(\sqrt{n})$ queries observes an acyclic subgraph (a collection of paths and trees with no cycles) with probability $1 - O(q^2 / n)$ under both $\mathcal{D}_1$ and $\mathcal{D}_2$ by a birthday-paradox collision bound; conditioned on seeing no cycle, the view distributions under $\mathcal{D}_1$ and $\mathcal{D}_2$ are statistically within $O(q^2 / n)$, forcing $q = \Omega(\sqrt{n})$.

## Depends on

- [Bounded-degree graph property testing model](bounded-degree-graph-property-testing-model.md)

## Proof depends on

- [Bounded-degree graph property testing model](bounded-degree-graph-property-testing-model.md)

## Background

- [Goldreich–Goldwasser–Ron: bipartiteness is testable](../../../ComputerScience/randomized-algorithms/property-testing-of-graphs-and-functions/bipartiteness-is-testable.md): In the dense adjacency-matrix model, bipartiteness is testable with $O_{\varepsilon}(1)$ queries.

## Sources

- O. Goldreich and D. Ron, "Property testing in bounded degree graphs", *Algorithmica* 32(2):302–343, 2002, Theorem 7.1, [https://doi.org/10.1007/s00453-001-0078-7](https://doi.org/10.1007/s00453-001-0078-7).
- O. Goldreich, *Introduction to Property Testing*, Cambridge University Press, 2017, Chapter 9, Theorem 9.19, [https://doi.org/10.1017/9781108135252](https://doi.org/10.1017/9781108135252).
