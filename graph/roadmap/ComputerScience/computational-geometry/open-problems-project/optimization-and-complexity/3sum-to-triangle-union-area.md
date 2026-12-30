# 3SUM-hardness of triangle union area

There is a real-RAM reduction **from three-set integer 3SUM to Triangle Measure**. It decides the sum question on sets of total size $n$ with $O(1)$ calls to an exact union-area solver, each on $O(n)$ planar triangles. For some constant $\eta>0$, its other work takes $O(n^{2-\eta})$ time.

The last step uses the area solver to answer a coverage question: all the covering triangles lie inside one target triangle, so the test compares their union area with that triangle’s area. The reduction gives an algorithm for 3SUM given a sufficiently fast area algorithm, not an area algorithm given a fast 3SUM solver.

## Depends on

- [Three-set integer 3SUM](three-set-integer-3sum.md)
- [Triangle union area](triangle-union-area.md)
- [Constant-call 3SUM reductions on the real RAM](constant-call-3sum-reductions.md)

## Proof depends on

- [From three-set 3SUM to triangle coverage](3sum-to-triangle-coverage.md)
- [Testing triangle coverage by area](triangle-coverage-by-area.md)

## Sources

- Erik D. Demaine, [*6.890 Algorithmic Lower Bounds, Lecture 21*](https://courses.csail.mit.edu/6.890/fall14/lectures/L21.pdf), MIT, 18 November 2014, pp. 2–5 (3SUM reduction budget and chain through GeomBase, Strips Cover Box and Triangles Cover Triangle to Triangle Measure).
- Virginia Vassilevska Williams, [*On some fine-grained questions in algorithms and complexity*](https://people.csail.mit.edu/virgi/eccentri.pdf), ICM 2018, author’s version, §4, pp. 12–13, item 5 and the paragraph after item 8 (Triangle Measure, number and sizes of instances).
- Timothy M. Chan, Virginia Vassilevska Williams and Yinzhan Xu, [*Hardness for Triangle Problems under Even More Believable Hypotheses: Reductions from Real APSP, Real 3SUM, and OV*](https://arxiv.org/abs/2203.08356v2), STOC 2022, arXiv version, pp. 2–3, especially footnote 2 (model).
