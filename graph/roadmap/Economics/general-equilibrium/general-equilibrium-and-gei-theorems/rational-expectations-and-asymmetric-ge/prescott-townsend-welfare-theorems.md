# Prescott-Townsend welfare theorems with private information

When agents trade lotteries over incentive-compatible contracts, both welfare theorems hold with respect to incentive-constrained efficiency: competitive equilibria are constrained optimal, and constrained optima are supported by prices and transfers.

**Setting.** Work in an incentive-constrained lottery economy with types $\theta\in\Theta$, consumption sets $X_\theta$ of admissible lotteries, linear utilities $U_\theta$, lottery prices $p\in\mathbb{R}^N$ and the intermediary cone $Y$. An allocation is nonsatiated if no $x_\theta$ maximizes $U_\theta$ on all of $X_\theta$. A competitive equilibrium with transfers $(T_\theta)$, $\sum_\theta\lambda_\theta T_\theta=0$, replaces the budget $p\cdot x\le 0$ by $p\cdot x\le T_\theta$.

**Theorem (Prescott and Townsend 1984).** (i) Every nonsatiated competitive equilibrium allocation is incentive-constrained Pareto optimal. (ii) For every nonsatiated incentive-constrained Pareto optimal allocation there are lottery prices $p\ne 0$ and transfers $(T_\theta)$ such that each $x_\theta$ minimizes $p\cdot x$ over $\{x\in X_\theta:U_\theta(x)\ge U_\theta(x_\theta)\}$ with $p\cdot x_\theta=T_\theta$, and $p\cdot y\le 0=p\cdot\sum_\theta\lambda_\theta x_\theta$ for all $y\in Y$; if moreover each type has a cheaper point,

$$
\exists\,x\in X_\theta:\ p\cdot x<T_\theta,
$$

this is a competitive equilibrium with transfers.

**Remarks.** Convexity comes from lotteries: $X_\theta$ is a polytope and $U_\theta$ is linear. Nonsatiation at the allocation replaces local nonsatiation, which fails at the maximum of a linear function on a compact set.

## Expansion

- First theorem: if $y_\theta$ Pareto dominates, mix toward a strictly better lottery to show $p\cdot y_\theta\ge 0$ for all types and $>0$ for one, contradicting $p\cdot\sum_\theta\lambda_\theta y_\theta\le 0$ on $Y$.
- Second theorem: separate the convex set of aggregate lotteries preferred by all types from the feasibility cone $Y$ by a hyperplane $p$.
- Use nonsatiation to show every supporting inequality is attained at $x_\theta$, defining $T_\theta=p\cdot x_\theta$.
- Under the cheaper-point condition, expenditure minimization implies utility maximization on the budget set.

## Depends on

- [Incentive-constrained lottery economy](incentive-constrained-lottery-economy.md)

## Proof depends on

None.

## Sources

- Prescott, E. C. and Townsend, R. M. (1984). Pareto optima and competitive equilibria with adverse selection and moral hazard. *Econometrica* 52(1), 21-45.
- Companion paper by the same authors: [Prescott and Townsend (1984), General competitive analysis in an economy with private information, *International Economic Review* 25(1), 1-20](https://doi.org/10.2307/2648863).
