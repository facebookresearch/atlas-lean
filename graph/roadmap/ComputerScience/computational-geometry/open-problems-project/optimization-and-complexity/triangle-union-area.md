# Triangle union area

The input to Triangle Measure is a family $T_1,\ldots,T_n$ of filled triangles in $\mathbb R^2$. Each triangle is the convex hull of its three vertices. The required output is the number

$$
\operatorname{area}\!\left(\bigcup_{i=1}^n T_i\right),
$$

where area is planar Lebesgue measure. Overlaps count only once. The task asks for the exact area, not the boundary of the union.

## Depends on

- [Filled triangle](../../delaunay-triangulations/filled-triangle.md)

## Proof depends on

This is a function problem definition.

## Sources

- Joseph S. B. Mitchell and Joseph O’Rourke, [*Computational Geometry Column 42*](https://arxiv.org/abs/cs/0108021v1), SIGACT News 32(3), 2001, arXiv version, p. 2, problem 11.
- Erik D. Demaine, [*6.890 Algorithmic Lower Bounds, Lecture 21*](https://courses.csail.mit.edu/6.890/fall14/lectures/L21.pdf), MIT, 18 November 2014, p. 5 (Triangle Measure and the area equality test).
