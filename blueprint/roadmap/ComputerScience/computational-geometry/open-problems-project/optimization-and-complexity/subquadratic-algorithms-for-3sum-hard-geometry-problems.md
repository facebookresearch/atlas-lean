# Subquadratic algorithms for 3SUM-hard geometry problems

**Question as posed (TOPP 11).** In the three-set form of 3SUM, three sets $A$, $B$ and $C$ of integers of total size $n$ are given, and the question is whether some $a\in A$, $b\in B$ and $c\in C$ satisfy $a+b=c$. The geometric targets in the question are *3SUM-hard* in the sense of Gajentaan and Overmars: a subquadratic algorithm for the target would yield one for 3SUM by reduction. In particular, for the target TOPP names, can the area of the union of $n$ planar triangles be computed on the real RAM in $O(n^{2-\delta})$ time for some fixed $\delta>0$? This is a specific instance of TOPP’s broader question about 3SUM-hard geometric problems.

**Known results.** Grønlund and Pettie give a deterministic real-RAM algorithm for 3SUM in $o(n^2)$ time. Chan improves the logarithmic savings, solving 3SUM for $n$ real numbers in $O((n^2/\log^2 n)(\log\log n)^{O(1)})$ time, and the same paper gives the first subquadratic results for some 3SUM-hard problems in computational geometry, such as deciding whether the interiors of a constant number of simple polygons have a common intersection.

Related Atlas material: [The 3SUM, APSP and Orthogonal Vectors hypotheses](../../../../TheoryOfComputation/fine-grained-complexity/fine-grained-hypotheses/the-3sum-apsp-and-orthogonal-vectors-hypotheses.md).

## Depends on

- [Three-set integer 3SUM (use $-C$ for the third set in the zero-sum notation)](../../../algebraic-and-numerical-algorithms/three-sum-reductions/three-sum-as-three-set-problems.md)
- [Real-RAM cost model (not an assumption of the conjectures)](../../../../TheoryOfComputation/fine-grained-complexity/real-hypotheses-and-combinatorial-matrix-multiplication/real-ram-real-3sum-real-apsp-hypotheses.md)

## Proof depends on

The question does not assume an answer.

## Expansion

State the reduction direction, its overhead and the model for each target problem. Keep a saving of logarithmic factors over quadratic time apart from a saving of a power $n^{\delta}$.

## Sources

- [The Open Problems Project, problem 11](https://topp.openproblem.net/p11).
- [On a class of O(n²) problems in computational geometry](https://doi.org/10.1016/0925-7721%2895%2900022-2).
- [More Logarithmic-factor Speedups for 3SUM, (median,+)-convolution, and Some Geometric 3SUM-hard Problems](https://doi.org/10.1145/3363541).
- Grønlund and Pettie, [Threesomes, Degenerates, and Love Triangles](https://doi.org/10.1145/3185378).
