# Testable graph properties have constant-query distance estimation

Let $\mathcal P$ be a testable graph property, in the sense of the linked testability page. Then for all reals $\varepsilon_1, \varepsilon_2$ with $0 \le \varepsilon_1 < \varepsilon_2 \le 1$ there is a number $Q(\varepsilon_1, \varepsilon_2)$, independent of the number of vertices, such that for every $n \ge 1$ some randomized algorithm, which may depend on $n$, $\varepsilon_1$ and $\varepsilon_2$ as testers do on the linked page, makes at most $Q(\varepsilon_1, \varepsilon_2)$ adjacency queries to an $n$-vertex graph $G$, accepts with probability at least $2/3$ when $G$ is $\varepsilon_1$-close to satisfying $\mathcal P$, and rejects with probability at least $2/3$ when $G$ is $\varepsilon_2$-far from satisfying it. For $\varepsilon_1 = 0$, being $0$-close means satisfying $\mathcal P$, and the algorithm is a tester with proximity parameter $\varepsilon_2$.

## Expansion

The source of this statement quotes it from Fischer and Newman and does not prove it. Expanding this node means breaking down the proof in Fischer and Newman's paper, listed below. That the theorem holds in the nonuniform form stated above, where the testers and the algorithm may depend on the number of vertices, is to be checked against that paper as well: the source above quotes the theorem under its Definition 1.1, which speaks of one algorithm.

## Depends on

- [Testable graph properties (two-sided error)](testable-graph-property.md): testability, closeness and farness.

## Proof depends on

None.

## Sources

- N. Alon, E. Fischer, I. Newman and A. Shapira, "A combinatorial characterization of the testable graph properties: it's all about regularity", *SIAM Journal on Computing* 39(1):143–167, 2009, <https://doi.org/10.1137/060667177>, read in the authors' copy of the full version, <https://www.math.tau.ac.il/~asafico/charac.pdf>, which predates the journal version (its references list Fischer and Newman's SIAM paper as to appear); these locators follow that copy's numbering, and the journal version, whose numbering may differ, was not read: Theorem 3 in Section 6, quoted there from Fischer and Newman, read here with the nonuniform convention for testers of the linked testability page. The sentence on $\varepsilon_1 = 0$ is derived here.
- E. Fischer and I. Newman, "Testing versus estimation of graph properties", *SIAM Journal on Computing* 37(2):482–501, 2007, <https://doi.org/10.1137/060652324> (not read; unverified).
