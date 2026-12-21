# Two-grid iteration

Let $A_h$ be an invertible $n_h \times n_h$ matrix (the fine-grid operator), $B_h$ an $n_h \times n_h$ matrix (the *smoother*, an approximate inverse of $A_h$, for instance $(D - L)^{-1}$ for Gauss–Seidel with $A_h = D - L - L^{\mathsf T}$, $D$ diagonal and $L$ strictly lower triangular, or $\omega D^{-1}$ for weighted Jacobi), a *prolongation* $Q_H \in \mathbb{R}^{n_h \times n_H}$ and a *restriction* $P_H \in \mathbb{R}^{n_H \times n_h}$ with $n_H < n_h$ such that $A_H = P_H A_h Q_H$ is invertible. For a right-hand side $f_h$, one *two-grid iteration* maps an iterate $u_i$ to $u_{i+1}$ by

1. presmoothing: $\bar u = u_i + B_h(f_h - A_h u_i)$;
2. coarse-grid correction: $r_H = P_H(f_h - A_h\bar u)$, $e_H = A_H^{-1} r_H$, $\bar{\bar u} = \bar u + Q_H e_H$;
3. postsmoothing: $u_{i+1} = \bar{\bar u} + B_h^{\mathsf T}(f_h - A_h\bar{\bar u})$.

The linked definition does not need this setting. The matrices $A_h$, $B_h$, $Q_H$ and $P_H$ may have entries in any commutative ring $R$, with rows and columns indexed by arbitrary finite sets, so neither the invertibility of $A_h$ or $A_H$ nor $n_H < n_h$ is assumed. In step 2, $A_H^{-1}$ is the matrix inverse with the convention that it is $0$ when $\det A_H$ is not a unit of $R$; then $e_H = 0$ and $\bar{\bar u} = \bar u$, and the iteration is presmoothing followed by postsmoothing. When $\det A_H$ is a unit, as under the hypotheses above, $A_H^{-1}$ is the inverse of $A_H$ and the definition performs steps 1–3 as written.

The error $e = A_h^{-1} f_h - u$ is multiplied in each iteration by $(I - B_h^{\mathsf T} A_h)(I - Q_H A_H^{-1} P_H A_h)(I - B_h A_h)$. A *multigrid* (V-cycle) iteration replaces the exact coarse solve in step 2 by one such iteration on the coarse grid, started from $0$, recursively down to a grid where the system is solved exactly. For the one-dimensional model problem with $N$ even, $n_h = N - 1$, $n_H = N/2 - 1$, $Q_H$ is linear interpolation and $P_H = \frac12 Q_H^{\mathsf T}$ is full weighting.

## Related topics

- [Galerkin coarse-grid operator for the one-dimensional model problem](galerkin-coarse-grid-operator-for-the-one-dimensional-model-problem.md)
- [Splitting iterations](../stationary-iterative-methods/splitting-iteration.md)

## Sources

- D. N. Arnold, *Lecture notes on Numerical Analysis of Partial Differential Equations*, version prepared for 2017–2018 (last modified 22 March 2018), University of Minnesota, MATH 8445–8446, Chapter 3, Section 3: the outline of the two-grid method, the transfer operators (3.9) with $P_H = \frac12 Q_H^{\mathsf T}$, Algorithm 3.1 (two-grid iteration) and Algorithm 3.2 (multigrid iteration). <https://www-users.cse.umn.edu/~arnold/8445-8446.17-18/notes.pdf>
- G. Strang, *Computational Science and Engineering*, draft sections for MIT OpenCourseWare 18.086, spring 2006, Section 6.3: the five steps of a two-grid cycle with smoother and post-smoother, the interpolation matrix $I$ and restriction $R = \frac12 I^{\mathsf T}$, and the V-cycle. <https://ocw.mit.edu/courses/18-086-mathematical-methods-for-engineers-ii-spring-2006/resources/am63/>
