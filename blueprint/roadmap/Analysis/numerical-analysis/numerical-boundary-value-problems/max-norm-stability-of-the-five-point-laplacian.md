# Maximum-norm stability of the five-point Laplacian

Let $N \ge 2$, and for $f : \Omega_h \to \mathbb{R}$ and $g : \Gamma_h \to \mathbb{R}$ let $u_h$ be the solution of the discrete Dirichlet problem $\Delta_h u_h = f$ on $\Omega_h$, $u_h = g$ on $\Gamma_h$ for the [five-point Laplacian](five-point-laplacian.md). Then

$$\max_{\bar\Omega_h} |u_h| \le \frac18 \max_{\Omega_h} |f| + \max_{\Gamma_h} |g| .$$

The bound is uniform in $h$, so the solution map $(f, g) \mapsto u_h$ is bounded in the maximum norm independently of the mesh. The comparison function $\varphi(x) = \tfrac14\bigl[(x_1 - \tfrac12)^2 + (x_2 - \tfrac12)^2\bigr]$ satisfies $\Delta_h \varphi = 1$ and $0 \le \varphi \le \tfrac18$, and the [discrete maximum principle](discrete-maximum-principle-five-point-laplacian.md) applied to $\pm u_h + \|f\|_\infty \varphi$ gives the estimate.

## Depends on

- [Five-point Laplacian](five-point-laplacian.md)

## Proof depends on

- [Discrete maximum principle, five-point Laplacian](discrete-maximum-principle-five-point-laplacian.md)
- [Unique solvability, five-point Dirichlet problem](unique-solvability-five-point-dirichlet-problem.md)

## Sources

- D. N. Arnold, *Lecture notes on Numerical Analysis of Partial Differential Equations*, version prepared for 2017–2018 (last modified 22 March 2018), University of Minnesota, MATH 8445–8446, Chapter 2, Section 2, Theorem 2.4, the estimate (2.3), and its proof with the comparison function. <https://www-users.cse.umn.edu/~arnold/8445-8446.17-18/notes.pdf>
