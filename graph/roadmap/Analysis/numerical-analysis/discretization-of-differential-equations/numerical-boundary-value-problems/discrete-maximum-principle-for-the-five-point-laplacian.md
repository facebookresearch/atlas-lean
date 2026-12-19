# Discrete maximum principle for the five-point Laplacian

Let $N \ge 2$ and let $\Delta_h$ be the [five-point Laplacian](five-point-laplacian.md) on the meshes $\Omega_h \subset \bar\Omega_h$ with boundary mesh $\Gamma_h$.

1. **Maximum principle.** If $v : \bar\Omega_h \to \mathbb{R}$ satisfies $\Delta_h v \ge 0$ on $\Omega_h$, then $\max_{\Omega_h} v \le \max_{\Gamma_h} v$, with equality if and only if $v$ is constant on $\bar\Omega_h$. The same holds with $\le$, $\min$ and $\ge$ in place of $\ge$, $\max$ and $\le$.
2. **Unique solvability.** For all $f : \Omega_h \to \mathbb{R}$ and $g : \Gamma_h \to \mathbb{R}$ the discrete Dirichlet problem $\Delta_h u_h = f$ on $\Omega_h$, $u_h = g$ on $\Gamma_h$ has exactly one solution.

If $v$ attains its maximum over $\bar\Omega_h$ at an interior point, then $4 v(x_0) \le \sum_{i=1}^{4} v(x_i) \le 4 v(x_0)$ over its four neighbors, so the maximum is attained at all of them, and it spreads through the connected mesh. Part 2 follows by applying both principles to the difference of two solutions.

## Depends on

- [Five-point Laplacian](five-point-laplacian.md)

## Proof depends on

## Related topics

- [Discrete maximum principle for the θ-scheme for the heat equation](../finite-difference-and-finite-volume-schemes/stability-of-finite-difference-schemes/discrete-maximum-principle-for-the-theta-scheme.md): the corresponding principle for time stepping of the heat equation.

## Sources

- D. N. Arnold, *Lecture notes on Numerical Analysis of Partial Differential Equations*, version prepared for 2017–2018 (last modified 22 March 2018), University of Minnesota, MATH 8445–8446, Chapter 2, Section 2, Theorem 2.2 (discrete maximum principle) with the remark on the minimum principle, and Theorem 2.3 (unique solvability). <https://www-users.cse.umn.edu/~arnold/8445-8446.17-18/notes.pdf>
