# Canonical testers for two-sided testing in the dense graph model

Fix an integer $n\ge 1$, a real $\varepsilon>0$ and an isomorphism-invariant property
$\mathcal P$ of simple graphs. A tester knows $n$ and $\varepsilon$. It must accept each
$n$-vertex graph in $\mathcal P$ with probability at least $2/3$ and reject with probability
at least $2/3$ each graph requiring at least $\varepsilon n^2$ edge changes to reach
$\mathcal P$. If there is no such graph in $\mathcal P$ of order $n$, every input is far.
There is no requirement on intermediate inputs.

Suppose such a tester makes at most $q$ adjacency queries per run, possibly adaptively,
where $q\ge 0$ is an integer. Then there is a tester with the same two guarantees that
samples a uniform set of

$$
s=\min\{n,18q\}
$$

vertices, queries all $\binom{s}{2}$ pairs in it and accepts exactly when the induced
subgraph belongs to a fixed set of isomorphism classes on $s$ vertices. The set may depend
on $n,\varepsilon$ and the tester. It need not consist of graphs satisfying $\mathcal P$.
Only the sample is random. No uniform algorithm for computing the acceptance set is required.
For $q=0$ the sample is empty. The bound is sufficient, not claimed optimal.

## Depends on

- [Testable graph properties (two-sided error)](testable-graph-property.md): two-sided testers and farness.
- [Property testing in the dense graph model](../dense-graph-property-testing-model.md): the adjacency oracle.

## Proof depends on

- [Randomized simulation on an induced sample](randomized-simulation-on-an-induced-sample.md)
- The binomial probability of at least five failures in nine independent trials.

## Expansion

Compare the exact constants and treatment of internal randomness in Goldreich and Trevisan
with Lemma 4.2 in the authors’ version of Alon and coauthors. Distinguish the randomized
$2q$ simulation from a deterministic decision at that size; see the
[one-query separation](two-vertices-do-not-suffice-for-edgelessness.md).

## Related topics

- [Goldreich–Trevisan: canonical testers suffice in the dense graph model](../canonical-testers-in-dense-graph-model.md): the one-sided form.

## Sources

The $18q$ bound is derived here by amplification. For the testing model and comparison:

- N. Alon, E. Fischer, I. Newman and A. Shapira, *A combinatorial characterization of the
  testable graph properties: it's all about regularity*, DOI 10.1137/060667177, authors’ full
  version, §1.1 and Lemma 4.2, for the testing model and the canonicalization question.
- O. Goldreich and L. Trevisan, *Three theorems regarding testing graph properties*, Random Structures & Algorithms 23(1) (2003), 23–57, DOI 10.1002/rsa.10078.
- N. Alon, E. Fischer, M. Krivelevich and M. Szegedy, *Efficient testing of large graphs*, Combinatorica 20(4) (2000), 451–476, DOI 10.1007/s004930070001.
