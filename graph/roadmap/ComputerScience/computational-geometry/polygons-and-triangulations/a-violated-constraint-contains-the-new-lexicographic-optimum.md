# A violated constraint contains the new lexicographic optimum

Let $h_1,\ldots,h_i$ be closed half-planes in $\mathbb{R}^2$, let $c\in\mathbb{R}^2$, and compare points by the lexicographic objective $K_c(p)=(c\cdot p,-p_x,-p_y)$. Suppose the program over $h_1\cap\cdots\cap h_{i-1}$ has a canonical optimum $v_{i-1}$, the unique maximizer of $K_c$. If $v_{i-1}\notin h_i$, the program over $h_1\cap\cdots\cap h_i$ is feasible, and $K_c$ has a maximizer on it, then its canonical optimum lies on the line bounding $h_i$.

## Depends on

- [Closed half-plane](../low-dimensional-linear-programming/closed-half-plane.md)

## Sources

- M. de Berg, O. Cheong, M. van Kreveld, and M. Overmars, *Computational Geometry: Algorithms and Applications*, 3rd ed., Springer, 2008: §4.3, p. 73 (the lexicographically smallest optimum convention); Lemma 4.5(ii) and its proof under that convention, pp. 73–74: “If $v_{i-1}\notin h_i$, then either $C_i=\varnothing$ or $v_i\in \ell_i$.”
- R. Seidel, [“Small-Dimensional Linear Programming and Convex Hulls Made Easy”](https://link.springer.com/content/pdf/10.1007/BF02574699.pdf), *Discrete & Computational Geometry* 6 (1991), 423–434: pp. 424–425 (when the previous optimum violates a new half-space, the new optimum lies on its bounding hyperplane; the optimum is made canonical by a lexicographic tie-break).
