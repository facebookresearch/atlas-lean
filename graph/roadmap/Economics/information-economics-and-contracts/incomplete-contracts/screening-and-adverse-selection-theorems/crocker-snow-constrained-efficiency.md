# Crocker–Snow constrained efficiency of insurance equilibria

Among allocations that respect private information and break even in aggregate, the Miyazaki–Wilson–Spence allocation cannot be Pareto improved, while the Rothschild–Stiglitz allocation is constrained efficient only when high risks are numerous enough.

**Setting.** Use the environment of the [Miyazaki–Wilson–Spence equilibrium](miyazaki-spence-cross-subsidy.md) with $u$ continuously differentiable, $u'>0$ and $u''<0$. An allocation $(x_H,x_L)$ is feasible if it satisfies both incentive constraints $V_i(x_i)\ge V_i(x_j)$ and aggregate budget balance $\lambda\pi_H(x_H)+(1-\lambda)\pi_L(x_L)\ge0$. It is incentive-constrained efficient if no feasible allocation gives both types weakly higher and one type strictly higher expected utility.

**Theorem (Crocker and Snow 1985).** (i) The Miyazaki–Wilson–Spence allocation is incentive-constrained efficient for every $\lambda\in(0,1)$. (ii) There is a threshold $\lambda^*\in(0,1)$, determined by $u$, $W$, $d$, $p_L$ and $p_H$, such that the Rothschild–Stiglitz allocation is incentive-constrained efficient if and only if $\lambda\ge\lambda^*$.

## Expansion

- Characterize the constrained Pareto frontier as the solutions of maximizing $V_L$ given a floor on $V_H$, subject to feasibility.
- Show the Miyazaki–Wilson–Spence allocation solves this program at the floor $\bar V_H$.
- Compute the marginal benefit to $L$ of a small subsidy at the Rothschild–Stiglitz pair; it is nonpositive exactly when $\lambda\ge\lambda^*$, by monotonicity in $\lambda$.

## Depends on

- [Miyazaki–Wilson–Spence cross-subsidizing equilibrium](miyazaki-spence-cross-subsidy.md)

## Proof depends on

- [Miyazaki–Wilson–Spence cross-subsidizing equilibrium](miyazaki-spence-cross-subsidy.md)

## Sources

- [Crocker and Snow (1985), The efficiency of competitive equilibria in insurance markets with asymmetric information, Journal of Public Economics 26, 207–219](https://doi.org/10.1016/0047-2727(85)90005-2)
