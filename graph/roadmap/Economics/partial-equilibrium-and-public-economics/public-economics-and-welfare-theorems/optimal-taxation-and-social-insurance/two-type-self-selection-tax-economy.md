# Two-type self-selection optimal tax economy

A two-type economy in which a planner who cannot observe wages offers consumption-income bundles and workers choose freely among them, so admissible tax schedules are exactly the resource-feasible, incentive-compatible pairs of bundles.

**Setting.** There are two types $i\in\{1,2\}$ with population masses $\pi_1,\pi_2>0$ and wage rates $0<w_1<w_2$. A type-$i$ worker who earns pre-tax income $y\ge0$ works $y/w_i$ hours and consumes $c\ge0$. All workers share a utility $U(c,L)$ that is twice continuously differentiable, strictly increasing in $c$, strictly decreasing in $L$ and strictly quasiconcave, with $U_c>0$ everywhere and $U_L<0$ for $L>0$. In income space type $i$ has utility $V_i(c,y)=U(c,y/w_i)$, with marginal rate of substitution

$$
M_i(c,y)=-\frac{\partial_yV_i(c,y)}{\partial_cV_i(c,y)}>0\qquad\text{for }y>0.
$$

Single crossing is assumed: $M_1(c,y)>M_2(c,y)$ for every $(c,y)$ with $y>0$.

**Definition (Two-type self-selection tax economy).** An allocation is a pair of bundles $(c_1,y_1),(c_2,y_2)\in\mathbb R_{\ge0}^2$. Given a revenue requirement $R\ge0$, it is feasible if

$$
\pi_1(y_1-c_1)+\pi_2(y_2-c_2)\ge R,
$$

and incentive compatible if

$$
V_1(c_1,y_1)\ge V_1(c_2,y_2),\qquad V_2(c_2,y_2)\ge V_2(c_1,y_1).
$$

A feasible incentive-compatible allocation is Pareto efficient if no other such allocation weakly raises both $V_1$ and $V_2$, one strictly. It is implemented by restricting the menu to the assigned bundles. An income tax can implement this menu if it may make unlisted incomes infeasible (for instance by requiring negative consumption there). If a feasible outside option is mandatory, additionally require each type to weakly prefer its assigned bundle to that option. At a bundle with $y_i>0$ the implicit marginal tax rate of type $i$ is $\tau_i=1-M_i(c_i,y_i)$.

## Depends on

None.

## Proof depends on

None.

## Sources

- Stiglitz (1982), Self-selection and Pareto efficient taxation, Journal of Public Economics: [doi:10.1016/0047-2727(82)90020-2](https://doi.org/10.1016/0047-2727(82)90020-2)
