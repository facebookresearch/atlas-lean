# Canonical testers for two-sided testing in the dense graph model

Let $\mathcal P$ be a graph property that can be tested on $n$-vertex graphs with $q = q(\varepsilon, n)$ adjacency queries, with two-sided error as on the linked testability page: graphs satisfying $\mathcal P$ are accepted, and graphs $\varepsilon$-far from satisfying it are rejected, each with probability at least $2/3$. Then $\mathcal P$ can also be tested on $n$-vertex graphs, with the same guarantee, by a tester of the following form: it chooses a set of $2q$ vertices uniformly at random, queries all pairs inside it, and accepts or rejects deterministically as a function of the isomorphism class of the induced subgraph on the sample, of $\varepsilon$ and of $n$. In particular this tester is non-adaptive and makes $\binom{2q}{2}$ queries. The set of sample graphs that it accepts may depend on $\varepsilon$ and $n$, and need not be the set of sample graphs that satisfy $\mathcal P$.

## Depends on

- [Testable graph properties (two-sided error)](testable-graph-property.md): two-sided testers and farness.
- [Property testing in the dense graph model](../dense-graph-property-testing-model.md): the adjacency oracle.

## Proof depends on

None.

## Related topics

- [Goldreich–Trevisan: canonical testers suffice in the dense graph model](../canonical-testers-in-dense-graph-model.md): the one-sided form.

## Sources

- N. Alon, E. Fischer, I. Newman and A. Shapira, "A combinatorial characterization of the testable graph properties: it's all about regularity", *SIAM Journal on Computing* 39(1):143–167, 2009, <https://doi.org/10.1137/060667177>, read in the authors' copy of the full version, <https://www.math.tau.ac.il/~asafico/charac.pdf>, which predates the journal version (its references list Fischer and Newman's SIAM paper as to appear); these locators follow that copy's numbering, and the journal version, whose numbering may differ, was not read: Lemma 4.2, which that paper attributes to Goldreich and Trevisan, extending Alon, Fischer, Krivelevich and Szegedy, and the paragraph after it with footnote 6 (the accepted sample graphs may depend on $\varepsilon$ and $n$ and differ from $\mathcal P$).
- O. Goldreich and L. Trevisan, "Three theorems regarding testing graph properties", *Random Structures & Algorithms* 23(1):23–57, 2003, <https://doi.org/10.1002/rsa.10078> (not read; unverified).
- N. Alon, E. Fischer, M. Krivelevich and M. Szegedy, "Efficient testing of large graphs", *Combinatorica* 20(4):451–476, 2000, <https://doi.org/10.1007/s004930070001> (not read; unverified).
