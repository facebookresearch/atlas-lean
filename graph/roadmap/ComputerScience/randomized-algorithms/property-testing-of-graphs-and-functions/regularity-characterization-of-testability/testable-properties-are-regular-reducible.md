# Testable graph properties are regular-reducible

Every graph property that is testable with two-sided error and a number of queries depending only on the proximity parameter, as on the linked testability page, is regular-reducible.

## Proof sketch

Let $\mathcal P$ be testable, fix $n$ and $\delta$ (replacing $\delta$ by $1/13$ if $\delta \ge 1/12$), and take a canonical tester for proximity $\delta$ on $n$-vertex graphs: it samples $q \le q(\delta)$ vertices and accepts exactly when the sample induces a member of a set $\mathcal A$ of graphs on $q$ vertices (the linked deterministic construction suffices: if the original query bound is $Q(\delta)$, take $q=\min\{n,18\max(1,Q(\delta))\}$, using the larger query budget even for a zero-query tester). Choose $k$ and $\gamma$ from the induced counting estimate for $\delta$ and $q$, and $T = T(k, \gamma)$ from the regularity lemma. Let $\mathcal I$ be the finite set of regularity instances with error parameter $\gamma$, order between $k$ and $T$, and densities in a fine grid of step $\delta \gamma^2/(50 q^2)$, and let $\mathcal R_n$ consist of the instances $R \in \mathcal I$ with $\sum_{H \in \mathcal A} \mathrm{IC}(H, R) \ge 1/2$. The number and complexity of these instances depend only on $\delta$ and $\mathcal P$.

- If $G$ satisfies $\mathcal P$, at least two thirds of its $q$-sets induce members of $\mathcal A$. A $\gamma$-regular equipartition of order between $k$ and $T$ is close to an instance of $\mathcal I$, so $G$ is $\delta/q^2$-close to satisfying it; these few changes keep more than half of the $q$-sets inducing members of $\mathcal A$, so that instance lies in $\mathcal R_n$.
- If $G$ is $\varepsilon$-far from $\mathcal P$ with $\varepsilon > \delta$ and $(\varepsilon - \delta)$-close to satisfying some $R \in \mathcal R_n$, the graph $G'$ reached satisfies $R$, so nearly half of its $q$-sets induce members of $\mathcal A$; the tester then accepts $G'$ with probability above $1/3$, so $G'$ is not $\delta$-far from $\mathcal P$, while every graph $(\varepsilon - \delta)$-close to $G$ is $\delta$-far from $\mathcal P$.

## Depends on

- [Testable graph properties (two-sided error)](testable-graph-property.md): the hypothesis.
- [Regular-reducible graph properties](regular-reducible-graph-property.md): the conclusion.

## Proof depends on

- [Canonical testers for two-sided testing in the dense graph model](canonical-testers-for-two-sided-testing.md): the tester may be taken canonical.
- [Induced subgraph counts in graphs satisfying a regularity instance](induced-copies-in-graphs-satisfying-a-regularity-instance.md): the acceptance probability of the canonical tester on a graph satisfying an instance.
- [Szemerédi's regularity lemma for equipartitions](szemeredi-regularity-lemma-for-equipartitions.md): a regular equipartition of a graph in $\mathcal P$.
- [An equipartition close to a regularity instance gives closeness to satisfying it](near-instance-equipartition-is-close-to-the-instance.md): rounding the densities to the grid.

## Sources

- N. Alon, E. Fischer, I. Newman and A. Shapira, "A combinatorial characterization of the testable graph properties: it's all about regularity", *SIAM Journal on Computing* 39(1):143–167, 2009, <https://doi.org/10.1137/060667177>, read in the authors' copy of the full version, <https://www.math.tau.ac.il/~asafico/charac.pdf>, which predates the journal version (its references list Fischer and Newman's SIAM paper as to appear); these locators follow that copy's numbering, and the journal version, whose numbering may differ, was not read: Lemma 4.1 (the statement) and its proof at the end of Section 4, with footnote 7 (the grid of densities is a net). The source's proofs assume that the number of vertices is divisible by the small integers involved (Section 2.3, last paragraph), and this proof applies Lemma 2.3 to graphs of $\mathcal P$ without treating those with fewer than $T$ vertices, nor those whose classes are smaller than the class-size bound of the linked node on induced subgraph counts.
