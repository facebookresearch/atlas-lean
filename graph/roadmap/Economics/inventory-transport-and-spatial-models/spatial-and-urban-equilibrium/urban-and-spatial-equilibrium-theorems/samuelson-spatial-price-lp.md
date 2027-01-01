# Samuelson spatial price equilibrium by programming

Competitive equilibrium between regions separated by transport costs is equivalent to maximising net social payoff, consumer value minus production cost minus transport cost, and the regional prices are the multipliers of the balance constraints.

**Setting.** There are regions $i=1,\dots,m$. Region $j$ has continuous strictly decreasing inverse demand $D_j$ and region $i$ continuous strictly increasing inverse supply $S_i$, both on $[0,\infty)$. Shipping one unit from $i$ to $j$ costs $t_{ij}\ge 0$ with $t_{ii}=0$. Flows $x_{ij}\ge 0$ give production $q_i=\sum_jx_{ij}$ and consumption $y_j=\sum_ix_{ij}$. Net social payoff is

$$
\mathrm{NSP}(x)=\sum_j\int_0^{y_j}D_j(\eta)\,d\eta-\sum_i\int_0^{q_i}S_i(\eta)\,d\eta-\sum_{i,j}t_{ij}x_{ij}.
$$

A spatial price equilibrium is a flow $x\ge 0$ such that, with demand prices $\rho_j=D_j(y_j)$ and supply prices $\pi_i=S_i(q_i)$, $\rho_j\le\pi_i+t_{ij}$ for all $i,j$, with equality whenever $x_{ij}>0$.

**Theorem (Samuelson 1952).**

1. A flow $x\ge 0$ maximises $\mathrm{NSP}$ if and only if it is a spatial price equilibrium.
2. If $\mathrm{NSP}$ attains its maximum (for instance with linear demand and supply), then equilibrium production, consumption and prices are unique, though flows need not be; $\rho_j$ and $\pi_i$ are the multipliers of the balance constraints defining $y_j$ and $q_i$.

## Expansion

- $\mathrm{NSP}$ is concave in $x$ because $D_j$ decreases and $S_i$ increases, and the constraints are linear, so Kuhn–Tucker conditions are necessary and sufficient.
- The partial derivative in $x_{ij}$ is $D_j(y_j)-S_i(q_i)-t_{ij}$, and complementary slackness gives the no-arbitrage conditions.
- Strict monotonicity makes $\mathrm{NSP}$ strictly concave in $(y,q)$, giving uniqueness of quantities and hence prices.

## Depends on

None.

## Proof depends on

None.

## Sources

- Samuelson, P. A. (1952). Spatial price equilibrium and linear programming. American Economic Review 42(3), 283–303.
- Related record: [Hartwick, J. M., General spatial price equilibrium (Queen's University working paper restating Samuelson's extremum characterisation)](https://ideas.repec.org/p/qed/wpaper/57.html)
