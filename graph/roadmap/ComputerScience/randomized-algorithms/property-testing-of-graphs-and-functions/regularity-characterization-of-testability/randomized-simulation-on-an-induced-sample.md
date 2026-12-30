# Randomized simulation on an induced sample

Fix $n\ge 1$, $\varepsilon>0$ and a randomized algorithm $T$ making at most $q\ge 0$
adjacency queries on every run on an $n$-vertex simple graph, where $n,q$ are integers.
Queries may be adaptive. Put $s=\min\{n,2q\}$. There exists a function $a$ from isomorphism
classes of $s$-vertex graphs to $[0,1]$, depending only on $T,n,\varepsilon$, such that
for every graph $G$ on $\{1,\ldots,n\}$,

$$
\mathbb E_S\,a([G[S]])=\mathbb E_\pi\,\Pr[T(\pi G)\text{ accepts}].
$$

Here $S$ is a uniform $s$-element vertex set, $[G[S]]$ denotes the isomorphism class of the
induced graph, and $\pi G$ is a uniformly relabeled copy using a uniform permutation $\pi$.
The inner probability is over the coins of $T$. After querying all pairs in $S$, one may
accept with probability $a([G[S]])$. This preserves the two-sided guarantees of a tester
for an isomorphism-invariant property, not necessarily its acceptance probability on each
fixed labeling. For $q=0$ the sample is empty.

## Depends on

- [Testable graph properties (two-sided error)](testable-graph-property.md): two-sided testers and farness.
- [Property testing in the dense graph model](../dense-graph-property-testing-model.md): the adjacency oracle.

## Proof depends on

- Sampling without replacement and the conditional law of a uniform permutation given a partial bijection.

## Expansion

Check the conditional distribution of a new vertex after an adaptive transcript, including
repeated queries. Compare the order of the random choices with the one-sided construction.

## Sources

The simulation identity is derived here. For context see
N. Alon, E. Fischer, I. Newman and A. Shapira, *A combinatorial characterization of the
testable graph properties: it's all about regularity*, DOI 10.1137/060667177, authors’ full
version, §1.1 and Lemma 4.2, for the testing model and the canonicalization question.
