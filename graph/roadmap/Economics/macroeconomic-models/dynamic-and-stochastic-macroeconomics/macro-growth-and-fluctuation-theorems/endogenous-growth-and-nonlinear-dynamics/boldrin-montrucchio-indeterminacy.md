# Boldrin-Montrucchio any dynamics is optimal

Concave optimal growth places no restriction on dynamics when the planner is impatient enough: every twice continuously differentiable self-map of a compact convex state space is the optimal policy of some strictly concave reduced-form model, so chaos can be optimal.

**Setting.** Let $X\subseteq\mathbb{R}^n$ be compact and convex with nonempty interior, and let $\theta:X\to X$ be of class $C^2$ (on an open set containing $X$). Reduced-form models $(X,\Gamma,u,\beta)$ are taken with $\Gamma(x)=X$ for all $x$.

**Theorem (Boldrin and Montrucchio 1986).** There is $\beta^*\in(0,1)$ such that for every $\beta\in(0,\beta^*]$ there exists a return function $u:X\times X\to\mathbb{R}$ of class $C^2$ and strictly concave, such that the optimal policy of $(X,\Gamma,u,\beta)$ is single-valued and equals $\theta$:

$$
G(x)=\{\theta(x)\}\quad\text{for all }x\in X.
$$

In particular there are strictly concave optimal growth models whose optimal paths are chaotic.

## Depends on

- [Reduced-form dynamic optimization model](../dynamic-programming-and-optimal-growth/reduced-form-dynamic-optimization-model.md)

## Proof depends on

None.

## Expansion

- Choose a candidate value function $V(x)=-\frac{L}{2}\|x\|^2$ and a return of the form $u(x,y)=-\frac{1}{2}\|y-\theta(x)\|^2\cdot M+\beta\frac{L}{2}\|y\|^2+w(x)$ with constants $L,M>0$ and $w$ chosen to make $V$ the fixed point of the Bellman equation.
- Verify that, for fixed $x$, $u(x,y)+\beta V(y)$ is maximized exactly at $y=\theta(x)$.
- Bound the second derivatives of $\theta$ on compact $X$ and use $\alpha$-concavity to show $u$ is strictly concave jointly once $\beta$ is small relative to the curvature constants, which defines $\beta^*$.

## Sources

- [Boldrin and Montrucchio, On the indeterminacy of capital accumulation paths, Journal of Economic Theory 40 (1986)](https://www.sciencedirect.com/science/article/pii/0022053186900050)
