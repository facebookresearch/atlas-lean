# Regular-reducible graph properties

A graph property $\mathcal P$ is *regular-reducible* if for every $\delta > 0$ there is an integer $r = r_{\mathcal P}(\delta)$ such that for every number of vertices $n \ge 1$ there is a family $\mathcal R_n$ of at most $r$ regularity instances, each of complexity at most $r$, with the following two properties for every $\varepsilon > 0$ and every $n$-vertex graph $G$:

1. if $G$ satisfies $\mathcal P$, then $G$ is $\delta$-close to satisfying some $R \in \mathcal R_n$;
2. if $G$ is $\varepsilon$-far from satisfying $\mathcal P$, then $G$ is $(\varepsilon - \delta)$-far from satisfying every $R \in \mathcal R_n$.

The bound $r$ depends only on $\mathcal P$ and $\delta$, while the family may change with $n$, so that properties whose definition involves the number of vertices are covered. Closeness and farness are measured by $\varepsilon n^2$ edge changes, as on the linked testability page.

Degenerate cases: for $\varepsilon \le \delta$ the second property holds for every graph, since every graph is $(\varepsilon - \delta)$-far from every property when $\varepsilon - \delta \le 0$. The family $\mathcal R_n$ may be empty only when no $n$-vertex graph satisfies $\mathcal P$.

## Depends on

- [Regularity instances](regularity-instance.md): the instances, their complexity, and closeness to satisfying one.
- [Testable graph properties (two-sided error)](testable-graph-property.md): closeness and farness from a property.

## Proof depends on

None.

## Sources

- N. Alon, E. Fischer, I. Newman and A. Shapira, "A combinatorial characterization of the testable graph properties: it's all about regularity", *SIAM Journal on Computing* 39(1):143–167, 2009, <https://doi.org/10.1137/060667177>, read in the authors' copy of the full version, <https://www.math.tau.ac.il/~asafico/charac.pdf>, which predates the journal version (its references list Fischer and Newman's SIAM paper as to appear); these locators follow that copy's numbering, and the journal version, whose numbering may differ, was not read: Definition 2.6 (regular-reducible) with its footnote 3 (the family may depend on $n$). The proof of Lemma 4.1 notes that the second property needs no argument when $\delta \ge \varepsilon$; the remark on an empty family is derived here.
