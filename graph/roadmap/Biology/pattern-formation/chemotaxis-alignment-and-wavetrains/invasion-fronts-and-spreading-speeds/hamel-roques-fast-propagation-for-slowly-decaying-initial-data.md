# Hamel-Roques theorem on fast propagation for KPP equations with slowly decaying initial conditions

For KPP reaction–diffusion equations, initial data with a regular tail decaying more slowly than every exponential make all level sets move infinitely fast, located through the inverse image of the tail at levels near $e^{-f'(0)t}$.

Let $f \in C^1([0, 1])$ with $f(0) = f(1) = 0$, $f'(0) > 0$, $f > 0$ on $(0, 1)$, $f(s) \le f'(0)s$ on $[0, 1]$, and $f(s) \ge f'(0)s - Ms^{1+\delta}$ on $[0, s_1]$ for some $M, \delta, s_1 > 0$. Let $u_0 \in C(\mathbb{R})$ with $0 \le u_0 \le 1$, $\liminf_{x \to -\infty} u_0(x) > 0$, and assume that on $[\xi_0, \infty)$ the function $u_0$ is of class $C^2$, positive and nonincreasing, with $u_0(x) \to 0$, $u_0(x)e^{\varepsilon x} \to \infty$ for every $\varepsilon > 0$ and $u_0''(x) = o(u_0(x))$ as $x \to \infty$. Let $u$ solve $u_t = u_{xx} + f(u)$ with $u(0) = u_0$, and for $\lambda \in (0, 1)$ let $E_\lambda(t) = \{x \in \mathbb{R} : u(t, x) = \lambda\}$.

**Theorem (Hamel–Roques 2010).** Under the hypotheses above, for all $\lambda \in (0, 1)$, $\varepsilon \in (0, f'(0))$ and $0 < \gamma < \Gamma$ there is $T$ such that for $t \ge T$ the set $E_\lambda(t)$ is nonempty and compact and

$$
E_\lambda(t) \subset \left\{ x \ge \xi_0 : \gamma\,e^{-(f'(0)+\varepsilon)t} \le u_0(x) \le \Gamma\,e^{-(f'(0)-\varepsilon)t} \right\} .
$$

The right-hand side is an inverse image of $u_0$ on $[\xi_0, \infty)$, which is needed because $u_0$ may have plateaus. Since the tail is subexponential, it follows that $\min E_\lambda(t)/t \to \infty$. By contrast, compactly supported initial data give level sets moving at the finite asymptotic speed $2\sqrt{f'(0)}$.

## Depends on

None.

## Proof depends on

- [Weak maximum principle for the heat equation](../../../../Analysis/partial-differential-equations/heat-equation/exists-mem-parabolic-boundary-is-max-on.md)
- [Fundamental solution of the heat equation](../../../../Analysis/partial-differential-equations/heat-equation/heat-kernel.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. KPP equation with a subexponential, regular initial tail
2. Comparison with the linearized equation and sub-solutions built from the tail using its regularity
3. Two-sided localization of level sets through the inverse image of the initial tail

## Sources

- [F. Hamel and L. Roques, *Fast propagation for KPP equations with slowly decaying initial conditions*, J. Differential Equations 249 (2010), 1726-1745](https://doi.org/10.1016/j.jde.2010.06.025)
