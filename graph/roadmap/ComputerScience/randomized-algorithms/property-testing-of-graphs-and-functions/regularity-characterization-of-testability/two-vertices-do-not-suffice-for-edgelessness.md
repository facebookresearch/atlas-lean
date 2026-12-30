# Two vertices do not suffice for a deterministic decision on edgelessness

On simple graphs with $n=5$ let the property be having no edges, and let $\varepsilon=6/25$.
Require acceptance with probability at least $2/3$ on the empty graph and rejection with
probability at least $2/3$ on every graph with at least six edges, the graphs at least
$\varepsilon n^2$ edge changes from the property.

There is a randomized tester with one adjacency query satisfying both requirements. No
tester that takes a uniform two-element vertex set and decides deterministically from the
isomorphism class of its induced graph satisfies both. The selection of the set is still
random; the restriction concerns only the decision after sampling.

## Depends on

- [Testable graph properties (two-sided error)](testable-graph-property.md): two-sided testers and farness.
- [Property testing in the dense graph model](../dense-graph-property-testing-model.md): the adjacency oracle.

## Proof depends on

- A uniform pair in a five-vertex graph with $m$ edges is an edge with probability $m/10$.

## Expansion

Check the inclusive farness threshold and both possible sample isomorphism classes. Compare
with the query-count convention used for the canonical tester in Lemma 4.2.

## Sources

The separation for this fixed size and proximity is derived here. For the model see
N. Alon, E. Fischer, I. Newman and A. Shapira, *A combinatorial characterization of the
testable graph properties: it's all about regularity*, DOI 10.1137/060667177, authors’ full
version, §1.1 and Lemma 4.2, for the testing model and the canonicalization question.
