# McKenzie efficiency of Ricardian world specialization

In a Ricardian world with many countries and many goods, a production allocation lies on the world efficiency frontier exactly when some positive country wages make every good produced only by countries with minimal wage-adjusted labor cost.

**Setting.** Countries $c=1,\dots,C$ have labor $L_c>0$ and goods $g=1,\dots,G$ have unit labor requirements $a_{cg}\in(0,\infty)$, with $C,G\ge 1$. An allocation assigns labor $\ell_{cg}\ge 0$ with $\sum_g\ell_{cg}=L_c$ for each $c$ (full employment) and yields world outputs

$$
y_g=\sum_{c=1}^C\frac{\ell_{cg}}{a_{cg}}.
$$

The output vector $y$ is efficient if no full-employment allocation yields $y'\ge y$ with $y'\neq y$. Trade is free and costless, as in [free-trade equilibrium](autarky-and-free-trade-equilibria.md).

**Theorem (McKenzie 1954).** A full-employment allocation is efficient if and only if there are wages $w_c>0$ for all $c$ such that, with $p_g=\min_cw_ca_{cg}$,

$$
\ell_{cg}>0\ \Longrightarrow\ w_c\,a_{cg}=p_g\quad\text{for all}\ c,g.
$$

That is, each good is produced only by countries at which it is cheapest given the wages.

## Expansion

- Show that the world production set is a polytope, so by the efficiency-price theorem for polyhedral sets an efficient point maximizes p dot y for some strictly positive price vector p.
- Dualize the linear program maximizing p dot y subject to country labor constraints: the dual variables are positive wages with w_c a_cg at least p_g, and complementary slackness gives the minimum-cost condition.
- Conversely, given positive wages satisfying the condition, show the allocation maximizes the value of world output at the prices p_g, which are strictly positive, so no feasible output vector dominates it.

## Depends on

- [Autarky and free-trade competitive equilibria of a trading economy](autarky-and-free-trade-equilibria.md)

## Proof depends on

None.

## Sources

- [McKenzie (1953-54), Specialization and efficiency in world production, Review of Economic Studies](https://doi.org/10.2307/2295770)
