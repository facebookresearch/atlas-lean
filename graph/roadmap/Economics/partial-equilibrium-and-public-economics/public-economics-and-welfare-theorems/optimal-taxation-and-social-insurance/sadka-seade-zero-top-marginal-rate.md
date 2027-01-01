# Sadka-Seade zero marginal tax at the top

In the continuum-of-skills optimal income tax problem with a bounded skill distribution, the highest-skill worker faces a zero marginal tax rate if the optimum is regular, unconstrained and separating at the top as below, and so does the lowest-skill worker under the same conditions at the bottom, when that worker supplies positive labor without bunching.

**Setting.** Skills $n$ lie in $[\underline n,\bar n]$ with $0<\underline n<\bar n<\infty$ and continuous density $f>0$. Type $n$ with consumption $c$ and income $y$ has utility $V(c,y;n)=U(c,y/n)$, where $U$ is twice continuously differentiable, $U_c>0$, $U_L<0$, strictly quasiconcave, and $M(c,y;n)=-V_y/V_c$ is strictly decreasing in $n$ (single crossing, as in the two-type economy). The planner chooses $(c(n),y(n))$ to maximize

$$
\int_{\underline n}^{\bar n}G\big(V(c(n),y(n);n)\big)f(n)\,dn
$$

with $G$ increasing, concave and differentiable, subject to $\int(y-c)f\,dn\ge R$ and incentive compatibility $V(c(n),y(n);n)\ge V(c(m),y(m);n)$ for all $n,m$. The marginal tax rate of type $n$ is $\tau(n)=1-M(c(n),y(n);n)$.

**Theorem (Sadka 1976; Seade 1977).** Let $(c,y)$ be a regular optimum with $y$ continuous and piecewise continuously differentiable. At each endpoint for which zero distortion is claimed, assume positive consumption and earnings in a neighborhood up to the endpoint, no binding participation or endpoint utility constraint, and a separating branch on which the interior control first-order condition and its endpoint limit apply.

1. If $y$ is strictly increasing on some interval $(\bar n-\delta,\bar n]$, then $\tau(\bar n)=0$.
2. If $y(\underline n)>0$ and $y$ is strictly increasing on some interval $[\underline n,\underline n+\delta)$, then $\tau(\underline n)=0$.

## Expansion

- Replace incentive compatibility by the local envelope condition on $u(n)=V(c(n),y(n);n)$ and monotonicity of $y$, using single crossing.
- Set up the optimal control problem with state $u$ and control $y$; derive the first-order condition linking $\tau(n)/(1-\tau(n))$ to the costate $\mu(n)$ divided by $f(n)$.
- Use the free-endpoint transversality conditions $\mu(\underline n)=\mu(\bar n)=0$.
- Conclude $\tau=0$ at each endpoint where the separating first-order condition holds.

## Depends on

- [Two-type self-selection optimal tax economy](two-type-self-selection-tax-economy.md)

## Proof depends on

- [Two-type self-selection optimal tax economy](two-type-self-selection-tax-economy.md)

## Sources

- Sadka (1976), On income distribution, incentive effects and optimal income taxation, Review of Economic Studies: [doi:10.2307/2297322](https://doi.org/10.2307/2297322)
- Seade (1977), On the shape of optimal tax schedules, Journal of Public Economics: [doi:10.1016/0047-2727(77)90046-9](https://doi.org/10.1016/0047-2727(77)90046-9)
