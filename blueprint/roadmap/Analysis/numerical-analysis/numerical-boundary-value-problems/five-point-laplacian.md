# Five-point Laplacian

Let $N \ge 2$ be an integer, $h = 1/N$ and $\Omega = (0, 1)^2$. The *interior mesh* is $\Omega_h = \{(mh, nh) : 1 \le m, n \le N - 1\}$, the *boundary mesh* $\Gamma_h$ is the set of points $(mh, nh)$, $m, n \in \mathbb{Z}$, that are not in $\Omega_h$ but have one of their four nearest neighbors $((m \pm 1)h, nh)$, $(mh, (n \pm 1)h)$ in $\Omega_h$ (the boundary mesh points other than the four corners), and $\bar\Omega_h = \Omega_h \cup \Gamma_h$. For a function $v : \bar\Omega_h \to \mathbb{R}$, written $v_{mn} = v(mh, nh)$, the *five-point Laplacian* is the function on $\Omega_h$

$$\Delta_h v(mh, nh) = \frac{v_{m+1,n} + v_{m-1,n} + v_{m,n+1} + v_{m,n-1} - 4 v_{mn}}{h^2},$$

the sum of the three-point second differences in $x$ and in $y$. For $f : \Omega_h \to \mathbb{R}$ and $g : \Gamma_h \to \mathbb{R}$, the *discrete Dirichlet problem* asks for $u_h : \bar\Omega_h \to \mathbb{R}$ with

$$\Delta_h u_h = f \text{ on } \Omega_h, \qquad u_h = g \text{ on } \Gamma_h ,$$

a linear system of $(N - 1)^2$ equations for the interior values. With unknowns and equations both ordered row by row, its matrix is symmetric, negative definite and block tridiagonal, with at most five nonzero entries in each row, as the source notes.

## Depends on

## Proof depends on

## Sources

- D. N. Arnold, *Lecture notes on Numerical Analysis of Partial Differential Equations*, version prepared for 2017–2018 (last modified 22 March 2018), University of Minnesota, MATH 8445–8446, Chapter 2, Section 1: the meshes $\Omega_h$, $\Gamma_h$, $\bar\Omega_h$, the discrete problem (2.2), the definition of $\Delta_h$ and the properties of its matrix. <https://www-users.cse.umn.edu/~arnold/8445-8446.17-18/notes.pdf>
