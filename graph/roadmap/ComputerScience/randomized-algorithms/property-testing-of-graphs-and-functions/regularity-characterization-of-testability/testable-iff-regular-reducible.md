# Testable dense graph properties are the regular-reducible ones

In the dense graph model, a graph property is testable with two-sided error and a number of queries that depends only on the proximity parameter if and only if it is regular-reducible. This links dense graph property testing to Szemerédi's regularity lemma: testing a property amounts to testing whether the input is close to satisfying one of boundedly many regularity instances.

## Statement

A graph property $\mathcal P$ (a set of finite simple graphs closed under isomorphism) is *testable* if there is a function $q$ such that for every number $n$ of vertices and every real $\varepsilon > 0$ some randomized algorithm, which may depend on $n$ and $\varepsilon$ (testers are nonuniform), makes at most $q(\varepsilon)$ adjacency queries to an $n$-vertex graph $G$, accepts with probability at least $2/3$ when $G$ satisfies $\mathcal P$, and rejects with probability at least $2/3$ when $G$ is $\varepsilon$-far from $\mathcal P$, that is, when every $n$-vertex graph satisfying $\mathcal P$ differs from $G$ in at least $\varepsilon n^2$ vertex pairs. It is *regular-reducible* if for every $\delta > 0$ there is $r$ such that for every $n \ge 1$ some family of at most $r$ regularity instances of complexity at most $r$ has, for every $\varepsilon > 0$ and every $n$-vertex graph $G$: if $G$ satisfies $\mathcal P$, then $G$ is $\delta$-close to satisfying one of them; and if $G$ is $\varepsilon$-far from $\mathcal P$, then $G$ is $(\varepsilon - \delta)$-far from satisfying each of them. The linked definition pages give these notions in full, with regularity instances, closeness and their degenerate cases.

Then $\mathcal P$ is testable if and only if $\mathcal P$ is regular-reducible.

## Depends on

- [Testable graph properties (two-sided error)](testable-graph-property.md): testability, closeness and farness.
- [Regular-reducible graph properties](regular-reducible-graph-property.md): regular-reducibility.
- [Property testing in the dense graph model](../dense-graph-property-testing-model.md): the model and graph properties.

## Proof depends on

- [Testable graph properties are regular-reducible](testable-properties-are-regular-reducible.md): the direction from testable to regular-reducible.
- [Regular-reducible graph properties are testable](regular-reducible-properties-are-testable.md): the converse.

## Remarks

The source's claims beyond the statement above. The characterization is qualitative: the testers it produces may make far more queries than the best tester of a property, because its proofs use the regularity lemma, whose bounds are of tower type (Section 2.2, the paragraph after Theorem 2). Section 7 uses it to prove again that triangle-freeness (Corollary 7.1) and $k$-colorability (Corollary 7.2) are testable, and, in a proof sketch, that for a random graph $I$ drawn from $G(n, 1/2)$ the property of being isomorphic to $I$ is with probability $1 - o(1)$ not testable (Corollary 7.3).

## Background

- [Triangle-freeness is testable with a constant number of queries](../triangle-freeness-is-testable.md): a property whose testability the characterization recovers.
- [Weak regularity lemma (Frieze–Kannan)](../../../../GraphTheory/random-graphs/graph-limits/exists-cut-norm-sub-partition-average-le.md): a weaker regularity statement in the cut-norm setting.

## Sources

- N. Alon, E. Fischer, I. Newman and A. Shapira, "A combinatorial characterization of the testable graph properties: it's all about regularity", *SIAM Journal on Computing* 39(1):143–167, 2009, <https://doi.org/10.1137/060667177>, read in the authors' copy of the full version, <https://www.math.tau.ac.il/~asafico/charac.pdf>, which predates the journal version (its references list Fischer and Newman's SIAM paper as to appear); these locators follow that copy's numbering, and the journal version, whose numbering may differ, was not read: Theorem 2 (Section 2.2), with Definition 1.1 and Definition 2.6, and its proof in Section 6, which combines Lemma 4.1 with the converse argument. Reading testers as nonuniform, so that the tester for $n$-vertex graphs may depend on $n$ as the family of instances does, is the convention of the linked testability page. The preliminary version appeared in the *Proceedings of the 38th Annual ACM Symposium on Theory of Computing* (STOC 2006), pp. 251–260, <https://doi.org/10.1145/1132516.1132555>, as the authors' copy states.
- O. Goldreich, *Introduction to Property Testing*, Cambridge University Press, 2017, Chapter 8, Section 8.5, <https://doi.org/10.1017/9781108135252> (not read; unverified).
