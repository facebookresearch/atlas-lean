# Satisfying a regularity instance is testable

For every regularity instance $R$, the property of satisfying $R$ is testable in the sense of the linked testability page, and in fact by one algorithm for all numbers of vertices: there are a function $q_R$ and a randomized algorithm that, for every $\varepsilon > 0$ and every input graph, makes at most $q_R(\varepsilon)$ adjacency queries, a bound that depends on $\varepsilon$ and on the order $k$ and error parameter $\gamma$ of $R$ but not on the number of vertices, accepts with probability at least $2/3$ every graph that satisfies $R$, and rejects with probability at least $2/3$ every graph that is $\varepsilon$-far from satisfying $R$.

## Proof sketch

The tester samples a set $Q$ of $q$ vertices, with $q$ depending only on $\varepsilon$, $k$ and $\gamma$, queries all pairs inside $Q$, and accepts exactly when the induced graph $G[Q]$ is $\gamma^4 \varepsilon / (200 k^2)$-close to satisfying $R$.

- If $G$ satisfies $R$, the sampling lemma gives, with probability at least $2/3$, an equipartition of $G[Q]$ whose densities and regularity are close to those of the equipartition of $G$; the lemma turning such an equipartition into closeness then shows that $G[Q]$ is close to satisfying $R$.
- If $G$ is $\varepsilon$-far from satisfying $R$ and $G[Q]$ were close to satisfying it, the equipartition of $G[Q]$ reached after the few changes is nearly regular with nearly the right densities; the sampling lemma, in its direction from the sample back to $G$, gives a similar equipartition of $G$, and the same closeness lemma makes $G$ $\varepsilon$-close to satisfying $R$, a contradiction. So $G[Q]$ is far, with probability at least $2/3$.

## Depends on

- [Regularity instances](regularity-instance.md): the instance and the property of satisfying it.
- [Testable graph properties (two-sided error)](testable-graph-property.md): testability.

## Proof depends on

- [A random sample keeps the regular equipartitions of a graph](sampling-preserves-regular-equipartitions.md): both directions of the sampling lemma.
- [An equipartition close to a regularity instance gives closeness to satisfying it](near-instance-equipartition-is-close-to-the-instance.md): used for the sample and for $G$.

## Sources

- N. Alon, E. Fischer, I. Newman and A. Shapira, "A combinatorial characterization of the testable graph properties: it's all about regularity", *SIAM Journal on Computing* 39(1):143–167, 2009, <https://doi.org/10.1137/060667177>, read in the authors' copy of the full version, <https://www.math.tau.ac.il/~asafico/charac.pdf>, which predates the journal version (its references list Fischer and Newman's SIAM paper as to appear); these locators follow that copy's numbering, and the journal version, whose numbering may differ, was not read: Theorem 1 (Section 2.1, the statement) and its proof in Section 6, with Claims 6.1 and 6.2 and the closing paragraph on the number of queries. The source's proof applies Corollary 3.8 to $G$ and to $G[Q]$ under its standing assumption that the number of vertices is divisible by the small integers involved (Section 2.3, last paragraph), which the linked closeness lemma states as a hypothesis.
