# From three-set 3SUM to triangle coverage

In the contained version of triangle coverage, a filled planar triangle $D$ of positive area and a family of filled triangles contained in $D$ are given. Decide whether the family covers all of $D$.

Three-set integer 3SUM reduces to this decision problem on the real RAM. In the constant-call convention, for total input size $n$ the reduction uses $O(1)$ coverage queries with $O(n)$ triangles each and $O(n^{2-\eta})$ work outside the queries for some fixed $\eta>0$.

## Depends on

- [Three-set integer 3SUM](three-set-integer-3sum.md)
- [Constant-call 3SUM reductions on the real RAM](constant-call-3sum-reductions.md)
- [Filled triangle](../../delaunay-triangulations/filled-triangle.md)

## Proof depends on

- [Three-set 3SUM on three horizontal lines](three-set-3sum-on-three-lines.md)
- [Triangulation theorem for simple polygons](../../polygons-and-triangulations/triangulation-theorem-for-simple-polygons.md)

## Expansion

Separate the GeomBase-to-strip reduction from the conversion of strips to contained triangles. Specify the gaps around the input points, the bounding rectangle and the decision polarity at the uncovered-point step. Account for clipping, including boundary contacts, and for the operation and output-size budgets of both conversions. The lecture gives the reduction scheme, not a numerical choice of gap width here.

## Sources

- Erik D. Demaine, [*6.890 Algorithmic Lower Bounds, Lecture 21*](https://courses.csail.mit.edu/6.890/fall14/lectures/L21.pdf), MIT, 18 November 2014, p. 2 (reduction budget), p. 3 (GeomBase), p. 4 (Strips Cover Box) and p. 5 (Triangles Cover Triangle and clipping).
- Aviv Adler, Neil Gurram and Andrea Lincoln, [*6.890 Lecture 21 – Scribe Notes*](https://courses.csail.mit.edu/6.890/fall14/scribe/lec21.pdf), MIT, 24 November 2014, §3.2.1, pp. 4–5 (gaps on three lines), and §3.2.6, pp. 8–9 (surrounding triangle and subdivision).
- Timothy M. Chan, Virginia Vassilevska Williams and Yinzhan Xu, [*Hardness for Triangle Problems under Even More Believable Hypotheses: Reductions from Real APSP, Real 3SUM, and OV*](https://arxiv.org/abs/2203.08356v2), STOC 2022, arXiv version, pp. 2–3, especially footnote 2 (model).
