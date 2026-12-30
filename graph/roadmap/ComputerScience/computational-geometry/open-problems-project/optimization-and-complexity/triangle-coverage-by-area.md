# Testing triangle coverage by area

Let $D$ be a closed planar triangle of positive area, and let $T_1,\ldots,T_m$ be closed, filled triangles, **each contained in** $D$. Then

$$
D\subseteq\bigcup_{i=1}^m T_i
\quad\Longleftrightarrow\quad
\operatorname{area}\!\left(\bigcup_{i=1}^m T_i\right)=\operatorname{area}(D).
$$

This is the test in the reduction from the contained version of triangle coverage to Triangle Measure: query the union area of the covering triangles and compare it with the area of $D$.

## Depends on

- [Triangle union area](triangle-union-area.md)
- [Filled triangle](../../delaunay-triangulations/filled-triangle.md)

## Proof depends on

Demaine gives the area criterion directly for the contained version.

## Sources

- Erik D. Demaine, [*6.890 Algorithmic Lower Bounds, Lecture 21*](https://courses.csail.mit.edu/6.890/fall14/lectures/L21.pdf), MIT, 18 November 2014, p. 5 (Triangles Cover Triangle, containment restriction, and Triangle Measure).
