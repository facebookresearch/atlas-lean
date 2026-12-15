# One-dimensional linear programming in linear time

Let $\ell$ be a line in $\mathbb{R}^2$, let $H$ be a set of $m$ closed half-planes, and let $K_c(p)=(c\cdot p,-p_x,-p_y)$ be restricted to $\ell$. In $O(m)$ time one can intersect the intervals $h\cap\ell$ for $h\in H$ and either report that their common intersection is empty, return the point in it that maximizes $K_c$, or return a ray in it along which $K_c$ increases. In the infeasible case, either a single half-plane $h$ with $h\cap\ell=\varnothing$, whose boundary is parallel to $\ell$, or two half-planes whose rays on $\ell$ are disjoint, certify emptiness.

## Depends on

- [Closed half-plane](../low-dimensional-linear-programming/closed-half-plane.md)

## Sources

- R. Seidel, [“Small-Dimensional Linear Programming and Convex Hulls Made Easy”](https://link.springer.com/content/pdf/10.1007/BF02574699.pdf), *Discrete & Computational Geometry* 6 (1991), 423–434: p. 425 (a one-dimensional linear program is solvable in time proportional to its constraints); Appendix, pp. 432–433 (the lexicographic base case, infeasibility test, and bounded or unbounded output).
- M. de Berg, O. Cheong, M. van Kreveld, and M. Overmars, *Computational Geometry: Algorithms and Applications*, 3rd ed., Springer, 2008: Lemma 4.6, p. 75 (the one-dimensional update in linear time).
