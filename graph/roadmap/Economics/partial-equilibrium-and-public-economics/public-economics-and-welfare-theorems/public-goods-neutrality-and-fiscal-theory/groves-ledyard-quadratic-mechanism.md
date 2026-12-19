# Groves-Ledyard mechanism attains Samuelson optimality

The Groves-Ledyard quadratic tax mechanism balances the budget for every message profile, and at any interior Nash equilibrium the marginal rates of substitution sum to marginal cost, so the equilibrium allocation is Pareto optimal.

**Setting.** Agents $i=1,\dots,n$, $n\ge3$, have private-good endowments $w_i>0$ and utilities $u_i(x_i,y)$, continuously differentiable, strictly increasing and quasiconcave. The public good $y$ is produced at constant marginal cost $c>0$. Each agent sends $m_i\in\mathbb R$; then $y=\sum_jm_j$, $\mu_{-i}=\frac1{n-1}\sum_{j\ne i}m_j$, $\sigma^2_{-i}=\frac1{n-2}\sum_{j\ne i}(m_j-\mu_{-i})^2$, and for a parameter $\gamma>0$ agent $i$ pays

$$
t_i(m)=\frac cn\,y+\frac\gamma2\Big[\frac{n-1}{n}(m_i-\mu_{-i})^2-\sigma^2_{-i}\Big],
$$

consuming $x_i=w_i-t_i(m)$.

**Theorem (Groves and Ledyard 1977).**

1. For every message profile, $\sum_it_i(m)=c\,y$.
2. At any Nash equilibrium $m^*$ with $y^*>0$, every $x_i^*>0$, and $\partial u_i/\partial x_i>0$ at each equilibrium bundle,

    $$
    \sum_{i=1}^n\frac{\partial u_i/\partial y}{\partial u_i/\partial x_i}=c ,
    $$

    and the allocation $(x^*,y^*)$ is Pareto optimal.

## Depends on

None.

## Proof depends on

None.

## Sources

- Groves and Ledyard (1977), Optimal allocation of public goods: a solution to the free rider problem, Econometrica: [doi:10.2307/1912672](https://doi.org/10.2307/1912672)
