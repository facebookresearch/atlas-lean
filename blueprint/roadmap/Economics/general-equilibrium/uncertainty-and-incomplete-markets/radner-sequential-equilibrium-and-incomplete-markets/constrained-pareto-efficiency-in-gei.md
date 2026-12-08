# Constrained Pareto efficiency in incomplete-markets economies

In an incomplete-markets economy, an equilibrium allocation is constrained Pareto efficient if no reallocation of asset portfolios and date-0 numeraire income alone, with prices and allocations in every commodity spot market adjusting to maintain equilibrium, yields a weak Pareto improvement.

Let $\mathcal{E}^{\mathrm{GEI}}$ be a [two-period GEI economy](incomplete-asset-market-gei-economy.md) and let $((p_0^*, p_1^*, q^*), (x_i^*, \theta_i^*)_{i \in I})$ be a [Radner sequential equilibrium](radner-sequential-equilibrium.md). Write $p_{0,1}$ for the date-0 price of good $1$.

A portfolio profile $\theta = (\theta_i)_{i \in I} \in (\mathbb{R}^J)^{|I|}$ with $\sum_{i \in I} \theta_i = 0$ and date-0 transfers $t = (t_i)_{i \in I} \in \mathbb{R}^{|I|}$ with $\sum_{i \in I} t_i = 0$, together with spot prices $(p_0, p_1)$ and an allocation $x = (x_i)_{i \in I}$, form a **constrained-feasible allocation** if every commodity spot market clears, at date 0 ($\sum_{i \in I} x_{i,0} = \sum_{i \in I} \omega_{i,0}$) and in every state $s \in S$ ($\sum_{i \in I} x_{i,s} = \sum_{i \in I} \omega_{i,s}$), and, given $(p_0, p_1, \theta_i, t_i)$, each consumer $i$ chooses $x_i$ to maximize $U_i(x_i)$ subject to

$$
p_0 \cdot (x_{i,0} - \omega_{i,0}) \le p_{0,1}\, t_i, \qquad p_s \cdot (x_{i,s} - \omega_{i,s}) \le \sum_{j=1}^{J} V_{s,j}(p_1) \theta_{i,j} \qquad (s \in S).
$$

The equilibrium allocation $x^*$ is **constrained Pareto efficient** if no constrained-feasible allocation $x$ satisfies $U_i(x_i) \ge U_i(x_i^*)$ for all $i \in I$ with strict inequality for at least one consumer, and **constrained suboptimal** otherwise.

This is the [constrained suboptimality](geanakoplos-polemarchakis-numeraire-asset-economy.md) of Geanakoplos and Polemarchakis, transposed to the GEI economy through their own reading of state $0$ as period $0$, where an extra asset pays the numeraire only in state $0$ and the planner reallocates it along with the other portfolios (discussion paper, p. 4 and p. 12).

## Depends on

- [Radner equilibrium of plans, prices, and price expectations](radner-sequential-equilibrium.md)
- [Pareto efficient allocation](../../first-welfare-theorem/is-pareto-efficient.md)
- [Geanakoplos–Polemarchakis economy with numeraire assets](geanakoplos-polemarchakis-numeraire-asset-economy.md)

## Proof depends on

None.

## Sources

- John D. Geanakoplos and Heraklis M. Polemarchakis, "Existence, regularity, and constrained suboptimality of competitive allocations when the asset market is incomplete", in *Uncertainty, Information, and Communication* (Essays in Honor of Kenneth J. Arrow, Vol. 3), Cambridge University Press, 1986, pp. 65–96, [doi:10.1017/CBO9780511983566.007](https://doi.org/10.1017/CBO9780511983566.007); Cowles Foundation Discussion Paper 764 (1985), definition of constrained suboptimality (pp. 9–10), state 0 read as period 0 (p. 4 and p. 12), and Section 7.
- Oliver D. Hart, "On the optimality of equilibrium when the market structure is incomplete", *Journal of Economic Theory* 11(3):418–443, 1975, [doi:10.1016/0022-0531(75)90028-9](https://doi.org/10.1016/0022-0531(75)90028-9), Section 2 (pp. 419–422).
