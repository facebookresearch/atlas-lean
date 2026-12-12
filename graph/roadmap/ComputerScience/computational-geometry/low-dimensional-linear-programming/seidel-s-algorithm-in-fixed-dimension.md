# Seidel's algorithm in fixed dimension

Let $h_1, \dots, h_n$ be closed halfspaces in $\mathbb{R}^d$ and $c \in \mathbb{R}^d$ an objective vector, and consider maximizing $c \cdot x$ over $h_1 \cap \dots \cap h_n$. Assume that every program on a subset of the constraints containing $h_1, \dots, h_d$ is bounded and, when feasible, has a unique optimal point, and that the constraints are in general position, so that this optimal point is a vertex lying on exactly $d$ of the bounding hyperplanes. (Uniqueness is needed: for maximizing $-x - y$ subject to $x, y \ge 0$ and $x + y \ge 2$ every point of a segment is optimal, although every vertex lies on exactly two constraint lines.)

Seidel's randomized incremental algorithm inserts $h_{d+1}, \dots, h_n$ in uniformly random order; when the current optimum violates the new constraint $h_i$, it solves recursively the $(d-1)$-dimensional program obtained by intersecting the earlier constraints with the hyperplane bounding $h_i$ and projecting $c$ onto it, solving one-dimensional programs directly, and it reports infeasibility when a recursive program is infeasible. It solves the program in expected time $O(n)$ for every fixed $d$, the expectation being over the insertion order only. The proof is a backwards analysis: the probability that the program after the insertion of the $j$-th randomly ordered constraint is feasible and has a different optimum is at most $d/j$, since that optimum is defined by $d$ of the constraints and depends only on the set inserted so far. An insertion that makes the program infeasible may trigger the recursive call with probability $1$, but it ends the algorithm, so its single recursive call is charged separately.

For $d=2$, the bounded specialization of de Berg, Cheong, van Kreveld, and Overmars fixes two objective-oriented half-planes before the random insertions, so that each feasible intermediate program has a unique lexicographically smallest optimum. When a randomly inserted half-plane violates the current optimum, the new optimum lies on its boundary and is found by a one-dimensional linear program in $O(i)$ time at insertion $i$. Of the $i$ randomly ordered half-planes, at most two have the property that removing them changes the optimum, so the last insertion changes it with probability at most $2/i$; the expected total time and worst-case storage are $O(n)$.

## Depends on

- [Linear program](../../../Geometry/convex-geometry/linear-and-integer-optimization/linear-programming/linear-program.md)
- [Average formula for the expected time over random orderings](../../randomized-algorithms/average-case-running-time/expected-time-uniform-permutation.md)

## Proof depends on

- [A violated constraint contains the new optimum](a-violated-constraint-contains-the-new-optimum.md)
- [The optimum changes with probability at most d/i](the-optimum-changes-with-probability-at-most-d-over-i.md)

## Sources

- R. Seidel, [“Small-Dimensional Linear Programming and Convex Hulls Made Easy”](https://link.springer.com/content/pdf/10.1007/BF02574699.pdf), *Discrete & Computational Geometry* 6 (1991), 423–434: §2, pp. 424–426 and Theorem 1 (the recursive algorithm, canonical optimum, backwards analysis, and $O(d!n)$ expected time); Appendix, pp. 432–434 (infeasible, bounded, and unbounded outputs).
- M. de Berg, O. Cheong, M. van Kreveld, and M. Overmars, [*Computational Geometry: Algorithms and Applications*](https://ics-websites.science.uu.nl/geobook/), 3rd ed., Springer, 2008: §§4.3–4.4, pp. 71–79, especially Lemmas 4.5, 4.6, and 4.8 (the two-dimensional bounded algorithm, its $2/i$ backwards analysis, and its expected time and storage); §4.5, pp. 79–82 (removing the artificial bounds).
- D. M. Mount, *CMSC 754: Computational Geometry*, lecture notes, University of Maryland, Spring 2020, <https://www.cs.umd.edu/class/spring2020/cmsc754/Lects/cmsc754-spring2020-lects.pdf>: Lecture 7, "Backwards Analysis for Randomized LP" and "Eliminating the Dependence on Dimension". For that calculation the notes treat all $i$ constraints, the first $d$ included, as randomly permuted, which gives $p_i = d/i$ and $T_d(n) = O(d!\,n)$; with the first $d$ constraints fixed, as in the algorithm stated here, the bound is $d/j$ for the $j$-th random constraint
