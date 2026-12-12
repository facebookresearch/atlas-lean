# Perfect Matching in NC

Is there a deterministic NC algorithm that decides whether a given graph has a perfect matching, and one that constructs a perfect matching when one exists, for bipartite graphs and for general graphs?

**Question.** The input is a finite simple graph $G$ on $n$ vertices, given by its adjacency matrix. A perfect matching is a set of edges covering every vertex exactly once. [The class NC](../../../TheoryOfComputation/complexity-classes/time-and-space-complexity-classes/nc.md) consists of the problems solvable by logspace-uniform families of Boolean circuits of size $n^{O(1)}$ and depth $O(\log^k n)$ for some constant $k$, with gates of bounded fan-in. The questions:

1. (Decision.) Is the language of graphs having a perfect matching in NC?
2. (Search.) Is there an NC circuit family that outputs a perfect matching of $G$ whenever one exists?

Each question is asked for bipartite graphs and for general graphs; the search question for general graphs is the strongest, and the analogous questions for maximum matchings are closely related.

## Depends on

- [The class NC](../../../TheoryOfComputation/complexity-classes/time-and-space-complexity-classes/nc.md)

## Proof depends on

None.

## What would settle it

Deterministic NC circuits for the decision or search problem settle the corresponding question positively; in particular, a derandomization of the isolation lemma for perfect matchings with polynomially many weight assignments computable in NC would do so. A negative answer would show that some problem in P is outside NC, and so would separate NC from P; under standard assumptions it is not expected, since the problems are already in randomized NC.

## Status

As of 2026-12-12, the cited sources pose this as an open question in the versions cited; this page does not certify its present status. The decision problem is in randomized NC by Lovász's test via the Tutte matrix (see [Tutte's matrix theorem and Lovász's randomized matching test](../../randomized-algorithms/algebraic-perfect-matching-tests/tutte-matrix-theorem.md)), and the search problem by Karp, Upfal and Wigderson and by Mulmuley, Vazirani and Vazirani via the isolation lemma (see [isolating weights determine the minimum perfect matching](../../randomized-algorithms/algebraic-perfect-matching-tests/mvv-isolating-determinant.md)). Fenner, Gurjar and Thierauf place bipartite perfect matching in quasi-NC (polylogarithmic depth, quasi-polynomial size), and Svensson and Tarnawski extend this to general graphs. Related space-bounded results include [Agarwala and Mertz's catalytic derandomization](../../../TheoryOfComputation/complexity-classes/catalytic-space-and-tree-evaluation/catalytic-randomness-and-time/bipartite-matching-in-lossy-nc.md).

## Sources

- K. Mulmuley, U. V. Vazirani and V. V. Vazirani, "Matching is as easy as matrix inversion", *Combinatorica* 7(1) (1987).
- R. M. Karp, E. Upfal and A. Wigderson, "Constructing a perfect matching is in random NC", *Combinatorica* 6(1) (1986).
- S. Fenner, R. Gurjar and T. Thierauf, "Bipartite perfect matching is in quasi-NC", STOC 2016, [ECCC TR15-177](https://eccc.weizmann.ac.il/report/2015/177/).
- O. Svensson and J. Tarnawski, "The matching problem in general graphs is in quasi-NC", FOCS 2017, [arXiv:1704.01929](https://arxiv.org/abs/1704.01929).
