# Du-Matano theorem on convergence and sharp thresholds for propagation in nonlinear diffusion problems

Bounded solutions of $u_t = u_{xx} + f(u)$ on the line with compactly supported data converge to a stationary state, and along monotone families of data bistable and combustion equations show a sharp extinction–propagation threshold.

Let $f$ be locally Lipschitz with $f(0) = 0$ and consider $u_t = u_{xx} + f(u)$ on $\mathbb{R}$ with bounded, nonnegative, compactly supported initial data. For the threshold statement let $f$ be bistable ($f(0) = f(\theta) = f(1) = 0$, $f < 0$ on $(0, \theta)$, $f > 0$ on $(\theta, 1)$, $f'(0) < 0$, $\int_0^1 f > 0$) and let $\phi_\sigma$ be a family of such data, continuous and increasing in $\sigma > 0$, with $\phi_\sigma \to 0$ as $\sigma \to 0$ and $\phi_\sigma > 1$ on a large interval for large $\sigma$.

**Theorem (Du–Matano 2010).** Under the hypotheses above every bounded solution converges locally uniformly to a stationary solution, which is either a constant zero of $f$ or a symmetric ground state $V(\cdot - x_0)$ with $V'' + f(V) = 0$, $V > 0$, $V(\pm\infty) = 0$. In the bistable case there is $\sigma^* > 0$ such that, writing $u_\sigma$ for the solution with data $\phi_\sigma$,

$$
\sigma < \sigma^* \Rightarrow u_\sigma \to 0 \ \text{uniformly}, \qquad \sigma > \sigma^* \Rightarrow u_\sigma \to 1 \ \text{locally uniformly}, \qquad u_{\sigma^*} \to V(\cdot - x_0) .
$$

For combustion nonlinearities the threshold solution converges instead to the ignition level $\theta$ locally uniformly.

## Depends on

None.

## Proof depends on

- [Weak maximum principle for the heat equation](../../../../Analysis/partial-differential-equations/heat-equation/exists-mem-parabolic-boundary-is-max-on.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Zero-number (Sturm) arguments and quasi-convergence of bounded solutions
2. Convergence of solutions with compactly supported data to stationary states
3. Sharp threshold dichotomy for monotone families of data

## Sources

- [Y. Du and H. Matano, *Convergence and sharp thresholds for propagation in nonlinear diffusion problems*, J. Eur. Math. Soc. 12 (2010), 279-312](https://doi.org/10.4171/JEMS/198)
