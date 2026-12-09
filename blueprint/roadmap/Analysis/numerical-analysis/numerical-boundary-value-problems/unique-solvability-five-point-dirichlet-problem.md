# Unique solvability, five-point Dirichlet problem

This page is about the discrete Dirichlet problem for the five-point Laplacian on the square mesh. It asks whether, for given interior data and boundary data, the discrete problem has a solution and whether that solution is unique.

Let $N \ge 2$ be an integer, let $h = 1/N$, and let $\Omega = (0,1)^2$ be the unit square. The interior mesh is $\Omega_h = \{(mh, nh) : 0 < m, n < N\}$. The boundary mesh $\Gamma_h$ is the set of mesh points $(mh, nh)$ on $\partial\Omega$ other than the four corners, and $\bar\Omega_h = \Omega_h \cup \Gamma_h$. Let $\Delta_h$ be the [five-point Laplacian](five-point-laplacian.md). For $v : \bar\Omega_h \to \mathbb{R}$ and $x \in \Omega_h$ it is
$$\Delta_h v(x) = \frac{v(x + h e_1) + v(x - h e_1) + v(x + h e_2) + v(x - h e_2) - 4 v(x)}{h^2},$$
where $e_1$ and $e_2$ are the unit coordinate vectors. Here $f$ is the interior data, $g$ is the boundary data, and a solution is a mesh function $u_h : \bar\Omega_h \to \mathbb{R}$.

**Theorem.** For all $f : \Omega_h \to \mathbb{R}$ and $g : \Gamma_h \to \mathbb{R}$ the discrete Dirichlet problem $\Delta_h u_h = f$ on $\Omega_h$, $u_h = g$ on $\Gamma_h$ has exactly one solution.

This follows by applying both the maximum and the minimum principle to the difference of two solutions.

## Depends on

- [Five-point Laplacian](five-point-laplacian.md)

## Proof depends on

- [Discrete maximum principle, five-point Laplacian](discrete-maximum-principle-five-point-laplacian.md)

## Sources

- D. N. Arnold, *Lecture notes on Numerical Analysis of Partial Differential Equations*, version prepared for 2017–2018 (last modified 22 March 2018), University of Minnesota, MATH 8445–8446, Chapter 2, Section 2, Theorem 2.3 (unique solvability). <https://www-users.cse.umn.edu/~arnold/8445-8446.17-18/notes.pdf>
