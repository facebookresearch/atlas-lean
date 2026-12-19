# Skiba threshold in convex-concave growth

When production is convex at low capital and concave at high capital, optimal growth splits the state space at a critical stock: poorer economies run capital down toward zero, richer ones converge to the high steady state, and at the threshold the planner is indifferent.

**Setting.** The planner maximizes $\int_0^\infty e^{-\rho t}u(c(t))\,dt$ subject to $\dot k=f(k)-c$, $c\ge0$, $k\ge0$, $k(0)=k_0>0$, with $\rho>0$. Assume $u$ is strictly increasing, strictly concave, of class $C^2$ on $(0,\infty)$, with $u'(0^+)=\infty$; $f$ is strictly increasing and of class $C^2$ on $[0,\infty)$ with $f(0)=0$, strictly convex on $[0,k_I]$ and strictly concave on $[k_I,\infty)$ for some $k_I>0$, and $\lim_{k\to\infty}f'(k)<\rho$. Assume further that

$$
f'(k)=\rho
$$

has exactly two positive solutions $k_\ell<k_I<k_h$.

**Theorem (Skiba 1978).** There is a critical stock $k_s\in(0,k_h)$ such that the optimal path from $k_0\in(0,k_s)$ satisfies $k(t)\to0$, the optimal path from $k_0>k_s$ converges monotonically to $k_h$, and from $k_0=k_s$ both a path to $0$ and a path to $k_h$ are optimal. The low root $k_\ell$ is never the limit of an optimal path from $k_0\ne k_\ell$.

## Depends on

None.

## Proof depends on

- [Global saddle-path stability of Ramsey-Cass-Koopmans growth](../../ramsey-cass-koopmans-growth/ramsey-saddle-path-stability-and-convergence.md)

## Expansion

- Write the canonical system $\dot k=f(k)-c$, $\dot c=\frac{u'(c)}{-u''(c)}\,(f'(k)-\rho)$ and classify the rest points: $k_h$ is a saddle and $k_\ell$ is an unstable node or focus.
- Trace the stable manifold of $k_h$ backward and the trajectories reaching $k=0$; both candidate policies are defined on overlapping intervals of $k_0$.
- Compare the values of the two candidates through the Hamiltonian identity $V(k_0)=\mathcal{H}(k_0)/\rho$ and show their difference changes sign exactly once, at $k_s$.

## Sources

- [Skiba, Optimal growth with a convex-concave production function, Econometrica 46 (1978)](https://doi.org/10.2307/1914229)
