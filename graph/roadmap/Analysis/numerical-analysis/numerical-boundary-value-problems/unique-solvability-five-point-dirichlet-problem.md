# Unique solvability: five-point Dirichlet problem

This page is about the discrete Dirichlet problem for the five-point Laplacian on a square mesh. You fix the discrete Laplacian at the interior mesh points and the values at the boundary mesh points. The question is whether this data determines a mesh function.

Let $N \ge 2$ and $h = 1/N$. Let $\bar\Omega_h$ be the mesh of points $(mh, nh)$ with $0 \le m, n \le N$ in the closed unit square $[0,1]^2$, leaving out its four corners. Its interior mesh $\Omega_h$ is the set of points with $0 < m, n < N$, and its boundary mesh is $\Gamma_h = \bar\Omega_h \setminus \Omega_h$. For $u_h : \bar\Omega_h \to \mathbb{R}$ and $x = (x_1, x_2) \in \Omega_h$, the [five-point Laplacian](five-point-laplacian.md) is
$$\Delta_h u_h(x) = \frac{u_h(x_1 + h, x_2) + u_h(x_1 - h, x_2) + u_h(x_1, x_2 + h) + u_h(x_1, x_2 - h) - 4 u_h(x)}{h^2}.$$

**Theorem.** For all $f : \Omega_h \to \mathbb{R}$ and $g : \Gamma_h \to \mathbb{R}$ the discrete Dirichlet problem $\Delta_h u_h = f$ on $\Omega_h$, $u_h = g$ on $\Gamma_h$ has exactly one solution.

Let $w$ be the difference of two solutions. Then $\Delta_h w = 0$ on $\Omega_h$ and $w = 0$ on $\Gamma_h$, so the maximum and minimum principles give $w = 0$. Once the boundary values are substituted, the problem is a square linear system, with one unknown $u_h(x)$ and one equation for each $x \in \Omega_h$. So uniqueness gives existence.

## Depends on

- [Five-point Laplacian](five-point-laplacian.md)

## Proof depends on

- [Discrete maximum principle: five-point Laplacian](discrete-maximum-principle-five-point-laplacian.md)

## Sources

- D. N. Arnold, *Lecture notes on Numerical Analysis of Partial Differential Equations*, version prepared for 2017–2018 (last modified 22 March 2018), University of Minnesota, MATH 8445–8446, Chapter 2, Section 2, Theorem 2.3 (unique solvability). <https://www-users.cse.umn.edu/~arnold/8445-8446.17-18/notes.pdf>
