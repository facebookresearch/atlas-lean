# Constrained Pareto efficiency in incomplete-markets economies

In an incomplete-markets economy, an equilibrium allocation is constrained Pareto efficient if a social planner who may reallocate date-0 consumption and asset portfolios while leaving date-1 spot markets to clear competitively cannot achieve a weak Pareto improvement.

Let $\mathcal{E}^{\mathrm{GEI}}$ be a [two-period GEI economy](incomplete-asset-market-gei-economy.md) and let $((p_0^*, p_1^*, q^*), (x_i^*, \theta_i^*)_{i \in I})$ be a [Radner sequential equilibrium](radner-sequential-equilibrium.md).

A date-0 portfolio profile $\theta = (\theta_i)_{i \in I} \in (\mathbb{R}^J)^{|I|}$ (with $\sum_{i \in I} \theta_i = 0$), date-0 consumption allocation $(x_{i,0})_{i \in I}$ (with $\sum_{i \in I} x_{i,0} = \sum_{i \in I} \omega_{i,0}$), and date-1 spot prices and allocations $(p_s, (x_{i,s})_{i \in I})_{s \in S}$ form a **constrained-feasible allocation** if in every state $s \in S$, spot markets clear ($\sum_{i \in I} x_{i,s} = \sum_{i \in I} \omega_{i,s}$), and given $(p_1, x_{i,0}, \theta_i)$ each consumer $i$ jointly chooses $(x_{i,s})_{s \in S}$ to maximize $U_i(x_{i,0}, (x_{i,s})_{s \in S})$ subject to all $|S|$ state-$s$ budget constraints simultaneously:

$$
p_s \cdot (x_{i,s} - \omega_{i,s}) \le \sum_{j=1}^{J} V_{s,j}(p_1) \theta_{i,j} \qquad (s \in S).
$$

The equilibrium allocation $x^*$ is **constrained Pareto efficient** (Geanakoplos–Polemarchakis 1986) if no constrained-feasible allocation $x$ satisfies $U_i(x_i) \ge U_i(x_i^*)$ for all $i \in I$ with strict inequality for at least one consumer.

## Depends on

- [Radner equilibrium of plans, prices, and price expectations](radner-sequential-equilibrium.md)
- [Pareto efficient allocation](../../first-welfare-theorem/is-pareto-efficient.md)

## Proof depends on

None.

## Sources

- John D. Geanakoplos and Heraklis M. Polemarchakis, "Existence, regularity, and constrained suboptimality of competitive allocations when the asset market is incomplete", in *Uncertainty, Information, and Communication* (Essays in Honor of Kenneth J. Arrow, Vol. 3), Cambridge University Press, 1986, pp. 65–96, [doi:10.1017/CBO9780511983566.007](https://doi.org/10.1017/CBO9780511983566.007), Section 1 (Definition of Constrained Suboptimality, pp. 68–70).
- Oliver D. Hart, "On the optimality of equilibrium when the market structure is incomplete", *Journal of Economic Theory* 11(3):418–443, 1975, [doi:10.1016/0022-0531(75)90028-9](https://doi.org/10.1016/0022-0531(75)90028-9), Section 2 (pp. 419–422).
