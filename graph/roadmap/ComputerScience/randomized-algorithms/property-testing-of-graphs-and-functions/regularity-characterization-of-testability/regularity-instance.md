# Regularity instances

A *regularity instance* $R$ consists of

- an error parameter $\gamma$ with $0 < \gamma \le 1$;
- an integer $k \ge 1$, its order;
- densities $\eta_{i,j} \in [0, 1]$, one for each pair $1 \le i < j \le k$;
- a set $\bar R$ of pairs $(i, j)$ with $1 \le i < j \le k$, of size at most $\gamma \binom{k}{2}$.

Its *complexity* is $\max(k, 1/\gamma)$. A finite simple graph $G$ *satisfies* $R$ if its vertex set has an equipartition $\{V_1, \dots, V_k\}$ of order $k$ such that every pair $(i, j) \notin \bar R$ has $(V_i, V_j)$ $\gamma$-regular and $d(V_i, V_j) = \eta_{i,j}$, where the equality of densities means that exactly $\lfloor \eta_{i,j} |V_i||V_j| \rfloor$ edges join $V_i$ and $V_j$. Nothing is required of the edges inside a class $V_i$, nor of the pairs in $\bar R$. Satisfying $R$ is a graph property (it is preserved by isomorphisms), so "$\varepsilon$-close to satisfying $R$" and "$\varepsilon$-far from satisfying $R$" have the meaning of the linked testability page.

Degenerate cases: since the classes of an equipartition are nonempty, no graph with fewer than $k$ vertices satisfies $R$; for $k = 1$ there are no pairs, and every graph with at least one vertex satisfies $R$.

## Depends on

- [Regular pairs and regular equipartitions](regular-pairs-and-regular-equipartitions.md): $\gamma$-regular pairs, densities and equipartitions.
- [Testable graph properties (two-sided error)](testable-graph-property.md): closeness and farness.

## Proof depends on

None.

## Sources

- N. Alon, E. Fischer, I. Newman and A. Shapira, "A combinatorial characterization of the testable graph properties: it's all about regularity", *SIAM Journal on Computing* 39(1):143–167, 2009, <https://doi.org/10.1137/060667177>, read in the authors' copy of the full version, <https://www.math.tau.ac.il/~asafico/charac.pdf>, which predates the journal version (its references list Fischer and Newman's SIAM paper as to appear); these locators follow that copy's numbering, and the journal version, whose numbering may differ, was not read: Definition 2.4 (regularity instance, satisfaction and complexity), Comment 2.5 (the floor convention for densities), and the remark after Comment 2.5 that no condition is put on the graph inside a class. The requirement $k \ge 1$ and the degenerate cases are derived here.
