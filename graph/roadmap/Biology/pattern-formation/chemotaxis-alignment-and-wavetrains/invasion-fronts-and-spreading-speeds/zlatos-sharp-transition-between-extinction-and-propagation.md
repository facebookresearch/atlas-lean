# Zlatos's theorem on the sharp transition between extinction and propagation of reaction

For ignition-type reaction–diffusion on the line with initial data $\chi_{[-L, L]}$, there is a single critical length $L_0$: shorter intervals quench, longer ones ignite and propagate.

Let $0 < \theta < 1$ and let $f$ be Lipschitz with $f = 0$ on $[0, \theta] \cup \{1\}$, $f > 0$ on $(\theta, 1)$, and $f$ nondecreasing on $(\theta, \theta + \delta)$ for some $\delta > 0$. Consider $u_t = u_{xx} + f(u)$ on $\mathbb{R}$ with $u(0, \cdot) = \chi_{[-L, L]}$, $L > 0$.

**Theorem (Zlatoš 2006).** Under the hypotheses above there is $L_0 > 0$ such that

$$
L < L_0 \Rightarrow \lim_{t \to \infty} \lVert u(t, \cdot) \rVert_{L^\infty(\mathbb{R})} \le \theta, \qquad L > L_0 \Rightarrow \lim_{t \to \infty} u(t, x) = 1 \ \text{locally uniformly in } x ,
$$

so quenching (the solution drops to the ignition level and burning stops) and propagation are separated by the single value $L_0$, at which neither propagation nor quenching below $\theta$ in finite time occurs.

## Depends on

None.

## Proof depends on

- [Weak maximum principle for the heat equation](../../../../Analysis/partial-differential-equations/heat-equation/exists-mem-parabolic-boundary-is-max-on.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Monotone dependence of solutions on the initial interval length
2. Comparison with stationary and traveling solutions and energy considerations
3. Uniqueness of the threshold value

## Sources

- [A. Zlatos, *Sharp transition between extinction and propagation of reaction*, J. Amer. Math. Soc. 19 (2006), 251-263](https://doi.org/10.1090/S0894-0347-05-00504-7)
