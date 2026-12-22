# Equilibria of the two-patch Allee model with nonlinear dispersal

**Model.** A population occupies two patches with densities $u$ (patch with an Allee effect) and $v$ (logistic patch), coupled by density-dependent (nonlinear) dispersal $\delta u(v-u)$ and $\delta v(u-v)$. After nondimensionalization,

$$\dot u = u\left(\frac{u}{m+u} - e - hu\right) + \delta u(v - u), \qquad \dot v = s v(1-v) + \delta v(u - v),$$

with $0 < e < 1$, $h, \delta, s > 0$ and $m$ real; the source takes $m>0$ as the strength of the Allee effect and $e$ the mortality in the Allee patch. Write $F_m$ for the [vector field](field.md) of this system on $\mathbb R^2$, and $J_m(u,v)$ for the [matrix](jacobian.md) with rows

$$\left(\frac{(2m+u)u}{(m+u)^2} - 2(h+\delta)u - e + \delta v,\ \ \delta u\right), \qquad \left(\delta v,\ \ s - 2(s+\delta)v + \delta u\right),$$

a quotient by $0$ being read as $0$ in both. Set

$$B = \frac{s\delta}{s+\delta}, \qquad Q_m(u) = (h+B)u^2 + \big[m(h+B) + e - 1 - B\big]u + m(e - B).$$

A [positive equilibrium](positive-equilibria.md) is a zero of $F_m$ with both coordinates positive. The [trace–determinant type](../../../../../../Analysis/ordinary-differential-equations/linear-systems-and-fundamental-matrices/linear-type-2.md) of a $2 \times 2$ real matrix is *saddle* when its determinant is negative, and *stable node* when its trace $\tau$ and determinant $\Delta$ satisfy $\tau < 0 < \Delta$ and $4\Delta \le \tau^2$. Write $E_0 = (0,0)$ and $E_v = \big(0, \tfrac{s}{s+\delta}\big)$.

**Theorem.**

1. For every real $m$, $E_0$ and $E_v$ are equilibria: $F_m(E_0) = F_m(E_v) = 0$.
2. For $m > 0$, a point $(u, v)$ is a positive equilibrium if and only if $u > 0$, $v = (s + \delta u)/(s+\delta)$ and $Q_m(u) = 0$.
3. If $e < B$, then for every $m > 0$ there is exactly one positive equilibrium.
4. If $e = B$ and $m > 0$, there is exactly one positive equilibrium when $m < 1/(h+B)$ and none when $m \ge 1/(h+B)$.
5. If $B < e$, then $m^* = (1 - \sqrt{e - B})^2/(h + B)$ is positive and there is $u_3 > 0$ with $Q_{m^*}(u) = (h+B)(u - u_3)^2$ for all $u$. Write $E_3 = \big(u_3, (s + \delta u_3)/(s+\delta)\big)$ and $w = (s + \delta u_3, \delta u_3)$. Then:
    - for $0 < m < m^*$ the positive equilibria are exactly two distinct points $z_1(m)$ and $z_2(m)$, the type of $J_m$ is saddle at $z_1(m)$ and stable node at $z_2(m)$, and both points tend to $E_3$ as $m$ increases to $m^*$;
    - for $m = m^*$, $E_3$ is the only positive equilibrium, and $J = J_{m^*}(E_3)$ satisfies $\det J = 0$, $\operatorname{tr} J < 0$, $J\,(s+\delta, \delta)^\top = 0$ and $w J = 0$;
    - the function $m \mapsto w \cdot F_m(E_3)$ has a nonzero derivative at $m^*$, and $t \mapsto w \cdot J_{m^*}\big(E_3 + t(s+\delta, \delta)\big)(s+\delta, \delta)^\top$ has a nonzero derivative at $t = 0$;
    - for $m > m^*$ there is no positive equilibrium.
6. For every real $m$, the type of $J_m(E_0)$ is saddle.
7. If $B < e$ and $m > 0$, then $E_v$ is [locally exponentially stable](../../../../../../Analysis/ordinary-differential-equations/stability-and-bifurcation/lyapunov-s-indirect-method/is-locally-exponentially-stable.md) for $\dot z = F_m(z)$: there are $r, C, \alpha > 0$ such that every solution $z$ defined on $[0, \infty)$ with $\|z(0) - E_v\| < r$ satisfies $\|z(t) - E_v\| \le C e^{-\alpha t}\|z(0) - E_v\|$ for all $t \ge 0$.
8. If $e < B$, then for every real $m$ the type of $J_m(E_v)$ is saddle.
9. For $m > 0$, $u \ge 0$ and every $v$, $F_m$ is differentiable at $(u, v)$ with derivative $J_m(u, v)$.

## Remarks

The source's claims beyond the statement above. Xia et al. conclude that a saddle-node bifurcation occurs at $E_3$ when $B<e<1$ and $m=m^*$ (Section 2.2, Theorem 2.8). Their proof checks the zero eigenvalue and the nondegeneracy conditions for Sotomayor's theorem. Item 5 states the corresponding conditions and the equilibrium branches, not the topological bifurcation conclusion.

## Sources

- Yue Xia, Lijuan Chen, Vaibhava Srivastava and Rana D. Parshad, "Stability and bifurcation analysis of a two-patch model with the Allee effect and dispersal", Mathematical Biosciences and Engineering 20 (2023), 19781–19807, <https://doi.org/10.3934/mbe.2023876>. Numbering as in arXiv:2310.10558v1: Section 2.1, system (2.1), Eq. (2.3) and the discriminant calculation defining $m^*$, Eq. (2.5), Theorems 2.2, 2.3 and 2.5(1)–(2); Section 2.2, Theorem 2.8 and its proof. The source assumes $m>0$; the all-real-$m$ clauses, stable-node classification, branch limits and exponential estimate are stated by the linked theorem.
