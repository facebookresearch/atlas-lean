# Energy invariance and passivity of port-Hamiltonian physics-informed world models

A learned port-Hamiltonian world model $\dot{x} = (J(x) - R(x))\nabla H_\theta(x) + g(x) u$ with skew-symmetric $J(x)$ and positive-semidefinite $R(x)$ satisfies exact energy balance, rendering energy sublevel sets invariant when unforced.

Let $D \subseteq \mathbb{R}^n$ be open, let $H_\theta : D \to \mathbb{R}$ be a $C^1$ learned Hamiltonian energy function (assumed bounded below, e.g. $H_\theta(x) \ge 0$, for passivity), and let $J, R : D \to \mathbb{R}^{n \times n}$ and $g : D \to \mathbb{R}^{n \times m}$ be locally Lipschitz matrix-valued fields satisfying $J(x)^\top = -J(x)$ (skew-symmetry) and $R(x) = R(x)^\top \succeq 0$ (positive semidefiniteness) for all $x \in D$. Consider the **port-Hamiltonian world model**

$$
\dot{x} = \bigl(J(x) - R(x)\bigr)\, \nabla H_\theta(x) + g(x) u, \qquad y = g(x)^\top \nabla H_\theta(x).
$$

Along every solution $x(t)$ with piecewise-continuous input $u(t)$:

1. **Exact energy balance and passivity.**

$$
\frac{d}{dt} H_\theta(x(t)) = -\nabla H_\theta(x(t))^\top R(x(t))\, \nabla H_\theta(x(t)) + y(t)^\top u(t) \le y(t)^\top u(t).
$$

2. **Invariant submanifolds and sublevel sets.** When $u \equiv 0$ and $R \equiv 0$ (conservative Hamiltonian neural network), $\frac{d}{dt} H_\theta(x(t)) = 0$, so every regular energy level set $H_\theta^{-1}(c)$ is flow-invariant; when $u \equiv 0$ and $R(x) \succeq 0$, every sublevel set $\{x \in D : H_\theta(x) \le c\}$ is positively invariant.

## Depends on

- [Tangency criterion for invariant submanifolds and conservation laws](tangency-criterion-for-invariant-submanifolds.md)

## Proof depends on

- [Tangency criterion for invariant submanifolds and conservation laws](tangency-criterion-for-invariant-submanifolds.md)

## Sources

- A. van der Schaft and D. Jeltsema, *Port-Hamiltonian Systems Theory: An Introductory Overview*, Foundations and Trends in Systems and Control 1(2–3) (2014), 173–378, Section 2.2 (energy balance and passivity). <https://doi.org/10.1561/9781601987877>
