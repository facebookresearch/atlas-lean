# Discrete maximum principle, five-point Laplacian

This page is about mesh functions on the square mesh whose five-point Laplacian has one sign on the interior mesh. It asks how the values of such a function on the interior mesh compare with its values on the boundary mesh.

Let $N \ge 2$ be an integer, let $h = 1/N$, and let $\Omega = (0,1)^2$ be the unit square. The interior mesh is $\Omega_h = \{(mh, nh) : 0 < m, n < N\}$. The boundary mesh $\Gamma_h$ is the set of mesh points $(mh, nh)$ on $\partial\Omega$ other than the four corners, and $\bar\Omega_h = \Omega_h \cup \Gamma_h$. Let $\Delta_h$ be the [five-point Laplacian](five-point-laplacian.md). For $v : \bar\Omega_h \to \mathbb{R}$ and $x \in \Omega_h$ it is
$$\Delta_h v(x) = \frac{v(x + h e_1) + v(x - h e_1) + v(x + h e_2) + v(x - h e_2) - 4 v(x)}{h^2},$$
where $e_1$ and $e_2$ are the unit coordinate vectors.

**Theorem.** If $v : \bar\Omega_h \to \mathbb{R}$ satisfies $\Delta_h v \ge 0$ on $\Omega_h$, then $\max_{\Omega_h} v \le \max_{\Gamma_h} v$, with equality if and only if $v$ is constant on $\bar\Omega_h$. The same holds with $\le$, $\min$ and $\ge$ in place of $\ge$, $\max$ and $\le$.

If $v$ attains its maximum over $\bar\Omega_h$ at an interior point $x_0$, then $4 v(x_0) \le \sum_{i=1}^{4} v(x_i) \le 4 v(x_0)$ over its four neighbors $x_1, \dots, x_4$. So the maximum is attained at all of them, and it spreads through the connected mesh.

## Depends on

- [Five-point Laplacian](five-point-laplacian.md)

## Proof depends on

None.

## Related topics

- [Monotone explicit schemes as convex combinations (discrete maximum principle)](../remaining-clauses-of-monotone-explicit-schemes-as-convex-com.md): the corresponding principle for explicit time stepping.

## Sources

- D. N. Arnold, *Lecture notes on Numerical Analysis of Partial Differential Equations*, version prepared for 2017–2018 (last modified 22 March 2018), University of Minnesota, MATH 8445–8446, Chapter 2, Section 2, Theorem 2.2 (discrete maximum principle) and the remark on the minimum principle. <https://www-users.cse.umn.edu/~arnold/8445-8446.17-18/notes.pdf>
