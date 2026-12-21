# Subquadratic algorithms for 3SUM-hard geometry problems

**Question as posed (TOPP 11).** In the three-set form of 3SUM, three sets $A$, $B$ and $C$ of integers of total size $n$ are given, and the question is whether some $a\in A$, $b\in B$ and $c\in C$ satisfy $a+b=c$. The geometric targets in the question are *3SUM-hard* in the sense of Gajentaan and Overmars: a subquadratic algorithm for the target would yield one for 3SUM by reduction. In particular, for the target TOPP names, can the area of the union of $n$ planar triangles be computed on the real RAM in $O(n^{2-\delta})$ time for some fixed $\delta>0$? This is a specific instance of TOPP’s broader question about 3SUM-hard geometric problems.

**Status, 5 December 2026.** TOPP’s revision of that date lists triangle union area as open. The [hardness reduction](3sum-to-triangle-union-area.md) uses an area solver to decide 3SUM, not a 3SUM solver to compute the area.

## Remarks

The source's claims beyond the statement above.

**Logarithmic savings.** Two historical real-RAM bounds illustrate the distinction between saving logarithmic factors and saving a fixed power of $n$:

- Grønlund and Pettie (Theorem 1.1 and footnote 3) decide whether three members of a set of $n$ reals sum to zero in deterministic time $O(n^2(\log\log n/\log n)^{2/3})$. They use real addition and comparison alongside Boolean operations, shifts, addition and comparison on $O(\log n)$-bit words.
- Chan (§§1–2 and Corollary 3.12) gives a deterministic $O((n^2/\log^2 n)(\log\log n)^{O(1)})$ bound for three sets of $n$ reals each, with the equation $a+b=c$. The word length $w$ satisfies $w=\Omega(\log n)$ and $w\le n^{o(1)}$. The same paper gives a [logarithmic saving for common polygon interiors](common-polygon-interiors.md), a different geometric problem.

Related Atlas material: [The 3SUM, APSP and Orthogonal Vectors hypotheses](../../../../TheoryOfComputation/fine-grained-complexity/fine-grained-hypotheses/the-3sum-apsp-and-orthogonal-vectors-hypotheses.md); [Distinct-position 3SUM as finitely many three-set problems](../../../algebraic-and-numerical-algorithms/three-sum-reductions/three-sum-as-three-set-problems.md); [Real RAM, the Real 3SUM hypothesis and the Real APSP hypothesis](../../../../TheoryOfComputation/fine-grained-complexity/real-hypotheses-and-combinatorial-matrix-multiplication/real-ram-real-3sum-real-apsp-hypotheses.md).

## Depends on

- [Three-set integer 3SUM](three-set-integer-3sum.md)
- [Constant-call 3SUM reductions on the real RAM](constant-call-3sum-reductions.md)
- [Triangle union area](triangle-union-area.md)
- [3SUM-hardness of triangle union area](3sum-to-triangle-union-area.md)

## Proof depends on

The question assumes neither a lower bound for 3SUM nor an answer to the area problem.

## Expansion

The target is a fixed power saving in total real-RAM time for exact union area. Keep the proof of hardness separate: the [coverage reduction](3sum-to-triangle-coverage.md) still needs the gap sizes, boundary cases and operation counts for its intermediate constructions. For [common polygon interiors](common-polygon-interiors.md), Chan (§1, pp. 3–4) states 3SUM-hardness, but a bound on the number and size of the polygon queries and the work outside them still needs a source. The polygon algorithm’s running time is not that overhead.

## Sources

- Erik D. Demaine, Joseph S. B. Mitchell and Joseph O’Rourke, [*The Open Problems Project*, problem 11](https://topp.openproblem.net/p11), revision of 5 December 2026, Statement, Status/Conjectures, Motivation and the last paragraph of Partial and Related Results.
- Joseph S. B. Mitchell and Joseph O’Rourke, [*Computational Geometry Column 42*](https://arxiv.org/abs/cs/0108021v1), SIGACT News 32(3), 2001, arXiv version, p. 2, problem 11 (three integer sets and triangle union area).
- Erik D. Demaine, [*6.890 Algorithmic Lower Bounds, Lecture 21*](https://courses.csail.mit.edu/6.890/fall14/lectures/L21.pdf), MIT, 18 November 2014, pp. 2–5 (reduction costs and direction through triangle coverage to Triangle Measure).
- Allan Grønlund and Seth Pettie, [*Threesomes, Degenerates, and Love Triangles*](https://arxiv.org/abs/1404.0799v3), FOCS 2014, arXiv version, pp. 1–2 (3SUM and geometric targets) and p. 5, Theorem 1.1 and footnote 3.
- Timothy M. Chan, [*More Logarithmic-Factor Speedups for 3SUM, (median,+)-Convolution, and Some Geometric 3SUM-Hard Problems*](https://tmc.web.engr.illinois.edu/3sum.pdf), ACM Transactions on Algorithms 16(1), 2020, author’s version of 9 September 2019, §§1–2, especially pp. 3–4 (polygon problems), and §3.4, Corollary 3.12.
