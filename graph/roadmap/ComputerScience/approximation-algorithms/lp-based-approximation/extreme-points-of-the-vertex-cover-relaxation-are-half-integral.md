# Extreme points of the vertex cover relaxation are half-integral

Let $G = (V, E)$ be a finite graph and let $P$ be the polyhedron of the vectors $x \in \mathbb{R}^V$ with $x_i + x_j \ge 1$ for every edge $(i, j) \in E$ and $x_i \ge 0$ for every $i \in V$. Every extreme point $x$ of $P$ (a point of $P$ that is not $\lambda x^1 + (1 - \lambda) x^2$ for $0 < \lambda < 1$ and points $x^1, x^2$ of $P$ distinct from $x$) satisfies $x_i \in \{0, 1/2, 1\}$ for all $i \in V$.

## Sources

- D. P. Williamson and D. B. Shmoys, *The Design of Approximation Algorithms*, Cambridge University Press, 2011, [electronic edition](https://www.designofapproxalgs.com/book.pdf): Exercise 1.5(a) (p. 32), which asks to prove this for the linear program that minimizes $\sum_{i \in V} w_i x_i$ over $P$ (the claim concerns the feasible region, not the weights), and the chapter notes (p. 34), which attribute it to G. L. Nemhauser and L. E. Trotter, Jr., "Vertex packings: structural properties and algorithms", *Mathematical Programming* 8 (1975), 232–248: "all extreme points of the linear programming relaxation of vertex cover have value $\{0, \frac12, 1\}$".
