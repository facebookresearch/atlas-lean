# Balasko-Shell Pareto optimality criterion in OLG

Balasko and Shell characterize Pareto optimality of competitive allocations in pure-exchange overlapping-generations economies: under uniform smoothness and curvature, an equilibrium allocation is optimal exactly when the sum of reciprocal price norms diverges.

**Setting.** Consider the [Multigood overlapping-generations exchange economy](multigood-olg-exchange-economy.md) with one consumer per generation and $\ell$ goods per date. Utilities are $C^2$, differentiably strictly increasing and strictly quasi-concave on the interior, with indifference surfaces closed in $\mathbb{R}^{2\ell}_{++}$. Let $(x,p)$ be a competitive equilibrium without money, with $p_t\in\mathbb{R}^{\ell}_{++}$, and assume Properties C, C′, G, B and B′ of Balasko–Shell Proposition 5.6: uniformly bounded consumption bounded away from zero, a uniform upper curvature bound on the indifference surfaces through equilibrium bundles and a positive uniform lower curvature bound on their feasible portions, and Property G's uniform positive lower and finite upper bounds on marginal utilities evaluated at the specified bundles. Let $\|\cdot\|$ be any norm on $\mathbb{R}^{\ell}$.

**Theorem (Balasko and Shell 1980).** Under these assumptions the equilibrium allocation $x$ is Pareto optimal if and only if

$$
\sum_{t=1}^{\infty}\frac{1}{\|p_t\|}=\infty .
$$

## Expansion

- Reduce optimality to the absence of small Pareto improvements, which are chains of transfers passed from each generation to the next.
- Use the curvature bounds to show that a transfer of value $\delta_t$ at prices $p_t$ forces the next transfer to grow by at least a term of order $\delta_t^{2}/\|p_t\|$.
- If the series diverges, such a chain must explode, so no improvement exists; if it converges, build a summable chain that strictly improves every generation.

## Depends on

- [Multigood overlapping-generations exchange economy](multigood-olg-exchange-economy.md)

## Proof depends on

- [Multigood overlapping-generations exchange economy](multigood-olg-exchange-economy.md)

## Sources

- [Balasko and Shell (1980), The overlapping-generations model, I: The case of pure exchange without money, Journal of Economic Theory 23(3), 281-306](https://doi.org/10.1016/0022-0531(80)90013-7)
