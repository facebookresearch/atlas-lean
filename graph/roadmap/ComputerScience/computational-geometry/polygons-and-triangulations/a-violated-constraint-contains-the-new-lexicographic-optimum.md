# A violated constraint contains the new lexicographic optimum

Let $h_1,\ldots,h_i$ be closed half-planes in $\mathbb{R}^2$, let $c\in\mathbb{R}^2$, and compare points by the lexicographic objective $K_c(p)=(c\cdot p,-p_x,-p_y)$. Suppose the program over $h_1\cap\cdots\cap h_{i-1}$ has a canonical optimum $v_{i-1}$. If $v_{i-1}\notin h_i$ and the program over $h_1\cap\cdots\cap h_i$ is feasible and bounded for $K_c$, then its canonical optimum lies on the line bounding $h_i$.

## Depends on

- [Closed half-plane](../low-dimensional-linear-programming/closed-half-plane.md)

## Sources

- R. Seidel, [“Small-Dimensional Linear Programming and Convex Hulls Made Easy”](https://link.springer.com/content/pdf/10.1007/BF02574699.pdf), *Discrete & Computational Geometry* 6 (1991), 423–434: pp. 424–425 (when the previous optimum violates a new half-space, the new optimum lies on its bounding hyperplane; the optimum is made canonical by a lexicographic tie-break).
