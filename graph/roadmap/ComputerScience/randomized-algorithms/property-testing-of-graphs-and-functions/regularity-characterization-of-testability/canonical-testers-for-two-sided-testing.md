# Canonical testers for two-sided testing in the dense graph model

A tester in the dense graph model is *canonical* if it chooses a set of vertices uniformly at random, queries all pairs inside it, and decides from the isomorphism class of the induced subgraph on the sample, from the proximity parameter $\varepsilon$ and from the number $n$ of vertices; it is then non-adaptive. This node covers the passage from an arbitrary tester of a graph property on $n$-vertex graphs, with two-sided error as on the linked testability page, to a canonical tester for the same property, with a sample whose size depends only on the number of queries of the original tester. The set of sample graphs that a canonical tester accepts may depend on $\varepsilon$ and $n$, and need not be the set of sample graphs that satisfy the property.

## Expansion

Settle the exact form of the canonical tester for two-sided error before stating it as a theorem: the number of sample vertices, whether the decision on the sample is deterministic or randomized, and the error probabilities that the canonical tester keeps. The source below states, as its Lemma 4.2, a form with $2q$ sample vertices, hence $\binom{2q}{2}$ queries, a deterministic decision, and the same guarantee as the original tester making $q = q(\varepsilon, n)$ queries; it quotes the result from Goldreich and Trevisan. That form is to be checked against Goldreich and Trevisan's paper (not read; unverified), listed below, or another settling source. The proof that testable properties are regular-reducible, on its own page in this folder, uses the deterministic decision to define the set of accepted sample graphs, and is to be checked against the form settled here.

## Depends on

- [Testable graph properties (two-sided error)](testable-graph-property.md): two-sided testers and farness.
- [Property testing in the dense graph model](../dense-graph-property-testing-model.md): the adjacency oracle.

## Proof depends on

None.

## Related topics

- [Goldreich–Trevisan: canonical testers suffice in the dense graph model](../canonical-testers-in-dense-graph-model.md): the one-sided form.

## Sources

- N. Alon, E. Fischer, I. Newman and A. Shapira, "A combinatorial characterization of the testable graph properties: it's all about regularity", *SIAM Journal on Computing* 39(1):143–167, 2009, <https://doi.org/10.1137/060667177>, read in the authors' copy of the full version, <https://www.math.tau.ac.il/~asafico/charac.pdf>, which predates the journal version (its references list Fischer and Newman's SIAM paper as to appear); these locators follow that copy's numbering, and the journal version, whose numbering may differ, was not read: Lemma 4.2, which that paper attributes to Goldreich and Trevisan, extending Alon, Fischer, Krivelevich and Szegedy, and the paragraph after it with footnote 6 (the accepted sample graphs may depend on $\varepsilon$ and $n$ and differ from the property).
- O. Goldreich and L. Trevisan, "Three theorems regarding testing graph properties", *Random Structures & Algorithms* 23(1):23–57, 2003, <https://doi.org/10.1002/rsa.10078> (not read; unverified).
- N. Alon, E. Fischer, M. Krivelevich and M. Szegedy, "Efficient testing of large graphs", *Combinatorica* 20(4):451–476, 2000, <https://doi.org/10.1007/s004930070001> (not read; unverified).
