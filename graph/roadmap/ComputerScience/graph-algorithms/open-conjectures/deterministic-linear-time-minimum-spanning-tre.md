# Deterministic linear-time minimum spanning forests in the comparison model

Does there exist a deterministic algorithm that computes a minimum spanning forest of every undirected graph with $n$ vertices and $m$ edges in $O(m+n)$ time when edge weights may only be compared with one another? Randomized algorithms achieve this bound in expectation.

**Model.** The input is a simple undirected graph $G=(V,E)$ given by adjacency lists, with $n=|V| \ge 1$ and $m=|E| \ge 0$, and a weight function $w : E \to U$ into a totally ordered set $U$. The algorithm runs on a pointer machine, or on a RAM that never operates on weights: each step manipulates pointers and indices at unit cost or compares two weights $w(e)$ and $w(f)$ at unit cost, and no arithmetic is performed on weights. Ties are broken by a fixed order on $E$, so all weights may be taken distinct.

**Output.** A spanning forest $F \subseteq E$, that is a maximal acyclic edge set, such that every edge $e \in E \setminus F$ is the heaviest edge on the unique cycle of $F \cup \{e\}$. With distinct weights this forest is unique, and for real weights it minimizes $\sum_{e \in F} w(e)$ over all spanning forests. Disconnected graphs are included, and for $m=0$ the output is $F=\emptyset$.

**Question.** Is there a deterministic algorithm $A$ and a constant $C$ such that for all $n \ge 1$, all $m \ge 0$ and every input as above, $A$ outputs the minimum spanning forest within $C(m+n)$ steps?

Write $T^*(m,n)$ for the least depth of a comparison decision tree that determines the minimum spanning forest of every graph with $n$ vertices and $m$ edges. Pettie and Ramachandran give a deterministic algorithm whose running time is $O(T^*(m,n))$, and every algorithm in the model above yields such a tree of depth at most its running time. Hence the question has a positive answer if and only if $T^*(m,n)=O(m+n)$.

## Depends on

- [Comparison trees](../../sorting-and-searching/algorithm-analysis-models/comparison-trees.md)

## Proof depends on

None.

## What would settle it

- A positive answer: a deterministic comparison-based algorithm with a proved $O(m+n)$ worst-case bound on every input, or a proof that $T^*(m,n)=O(m+n)$, which makes the Pettie–Ramachandran algorithm linear.
- A negative answer: a family of graphs on which every comparison decision tree for the minimum spanning forest has depth $\omega(m+n)$. Such a family would separate deterministic comparison complexity from the randomized linear expected bound.

## Status

As of 2026-12-12, the cited sources pose this as an open question in the versions cited; this page does not certify its present status. Karger, Klein and Tarjan give a randomized comparison-based algorithm running in $O(m+n)$ expected time. Chazelle's deterministic algorithm runs in $O(m\,\alpha(m,n))$ time, where $\alpha$ is an inverse of Ackermann's function. The Pettie–Ramachandran algorithm is optimal among comparison-based algorithms, but its exact running time is known only to lie between $\Omega(m+n)$ and $O(m\,\alpha(m,n))$; it runs in linear time on sufficiently dense graphs. When weights are integers that a word-RAM algorithm may manipulate, Fredman and Willard compute minimum spanning trees in linear time. A November 2026 preprint by Khanna, Putterman and Song claims a deterministic linear-time comparison-based algorithm; it is unrefereed in the version cited. Classical algorithms appear in [Kruskal's algorithm gives a minimum spanning forest](../spanning-trees-flows-matchings/kruskal-s-algorithm/kruskal-minimal.md).

## Sources

- D. R. Karger, P. N. Klein and R. E. Tarjan, "A randomized linear-time algorithm to find minimum spanning trees", Journal of the ACM 42(2) (1995) 321–328, [doi:10.1145/201019.201022](https://doi.org/10.1145/201019.201022).
- B. Chazelle, "A minimum spanning tree algorithm with inverse-Ackermann type complexity", Journal of the ACM 47(6) (2000) 1028–1047, [doi:10.1145/355541.355562](https://doi.org/10.1145/355541.355562).
- S. Pettie and V. Ramachandran, "An optimal minimum spanning tree algorithm", Journal of the ACM 49(1) (2002) 16–34, [doi:10.1145/505241.505243](https://doi.org/10.1145/505241.505243).
- M. L. Fredman and D. E. Willard, "Trans-dichotomous algorithms for minimum spanning trees and shortest paths", Journal of Computer and System Sciences 48(3) (1994) 533–551.
- S. Khanna, A. Putterman and J. Song, "A Deterministic Linear Time Algorithm for Minimum Spanning Tree", arXiv:2611.31187v1 (2026), unrefereed preprint.
