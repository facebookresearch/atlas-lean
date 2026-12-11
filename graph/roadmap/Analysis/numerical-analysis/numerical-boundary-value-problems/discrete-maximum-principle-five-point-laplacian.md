# Discrete maximum principle: five-point Laplacian

This page is about functions on a square mesh whose five-point discrete Laplacian has a fixed sign at every interior mesh point. It asks where such a function can reach its largest or smallest value.

Let $N \ge 2$ and $h = 1/N$. Let $\bar\Omega_h$ be the mesh of points $(mh, nh)$ with $0 \le m, n \le N$ in the closed unit square $[0,1]^2$, leaving out its four corners. Its interior mesh $\Omega_h$ is the set of points with $0 < m, n < N$, and its boundary mesh is $\Gamma_h = \bar\Omega_h \setminus \Omega_h$. For $v : \bar\Omega_h \to \mathbb{R}$ and $x = (x_1, x_2) \in \Omega_h$, the [five-point Laplacian](five-point-laplacian.md) is
$$\Delta_h v(x) = \frac{v(x_1 + h, x_2) + v(x_1 - h, x_2) + v(x_1, x_2 + h) + v(x_1, x_2 - h) - 4 v(x)}{h^2}.$$

**Theorem.** If $v : \bar\Omega_h \to \mathbb{R}$ satisfies $\Delta_h v \ge 0$ on $\Omega_h$, then $\max_{\Omega_h} v \le \max_{\Gamma_h} v$, with equality if and only if $v$ is constant on $\bar\Omega_h$. The same holds with $\le$, $\min$ and $\ge$ in place of $\ge$, $\max$ and $\le$.

Suppose $v$ reaches its maximum over $\bar\Omega_h$ at an interior point $x_0$ with neighbors $x_1, \dots, x_4$. Then $4 v(x_0) \le \sum_{i=1}^{4} v(x_i) \le 4 v(x_0)$, so $v$ also reaches the maximum at each neighbor, and this spreads through the connected mesh.

## Depends on

- [Five-point Laplacian](five-point-laplacian.md)

## Proof depends on

None.

## Related topics

- [Monotone explicit schemes as convex combinations (discrete maximum principle)](../remaining-clauses-of-monotone-explicit-schemes-as-convex-com.md): the corresponding principle for explicit time stepping.

## Sources

- D. N. Arnold, *Lecture notes on Numerical Analysis of Partial Differential Equations*, version prepared for 2017–2018 (last modified 22 March 2018), University of Minnesota, MATH 8445–8446, Chapter 2, Section 2, Theorem 2.2 (discrete maximum principle) and the remark after it on the minimum principle. <https://www-users.cse.umn.edu/~arnold/8445-8446.17-18/notes.pdf>
