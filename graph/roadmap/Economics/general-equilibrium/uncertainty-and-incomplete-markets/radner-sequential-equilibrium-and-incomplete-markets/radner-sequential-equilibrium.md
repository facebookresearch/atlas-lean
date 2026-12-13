# Radner equilibrium of plans, prices, and price expectations

A Radner sequential equilibrium specifies date-0 asset prices, state-contingent spot prices correctly anticipated by all agents, consumption plans, and asset portfolios such that every consumer optimizes sequentially and all commodity and asset markets clear.

Let $\mathcal{E}^{\mathrm{GEI}}$ be a [two-period GEI economy](incomplete-asset-market-gei-economy.md). A tuple $((p_0^*, p_1^*, q^*), (x_i^*, \theta_i^*)_{i \in I})$ with spot prices $p_0^* \in \mathbb{R}_+^L \setminus \{0\}$, $p_s^* \in \mathbb{R}_+^L \setminus \{0\}$ for each $s \in S$, asset prices $q^* \in \mathbb{R}^J$, consumption plans $x_i^* \in X_i$, and portfolios $\theta_i^* \in \mathbb{R}^J$ is a **Radner sequential equilibrium** if:

1. **Sequential consumer optimality (rational expectations):** given $(p_0^*, p_1^*, q^*)$, every consumer $i \in I$ maximizes $U_i(x_i)$ over all $(x_i, \theta_i) \in X_i \times \mathbb{R}^J$ satisfying the date-0 and date-1 sequential budget constraints;
2. **Commodity market clearing:** $\sum_{i \in I} x_{i,0}^* = \sum_{i \in I} \omega_{i,0}$ and $\sum_{i \in I} x_{i,s}^* = \sum_{i \in I} \omega_{i,s}$ for every $s \in S$;
3. **Asset market clearing:** $\sum_{i \in I} \theta_i^* = 0$ in $\mathbb{R}^J$.

## Depends on

- [Two-period general equilibrium economy with incomplete asset markets](incomplete-asset-market-gei-economy.md)

## Proof depends on

None.

## Sources

- Roy Radner, "Existence of Equilibrium of Plans, Prices, and Price Expectations in a Sequence of Markets", *Econometrica* 40(2):289–303, 1972, [doi:10.2307/1909407](https://doi.org/10.2307/1909407), Section 3 (Definition of Equilibrium of Plans, Prices, and Price Expectations, p. 294).
- John D. Geanakoplos and Heraklis M. Polemarchakis, "Existence, regularity, and constrained suboptimality of competitive allocations when the asset market is incomplete", in *Uncertainty, Information, and Communication* (Essays in Honor of Kenneth J. Arrow, Vol. 3), Cambridge University Press, 1986, pp. 65–96, [doi:10.1017/CBO9780511983566.007](https://doi.org/10.1017/CBO9780511983566.007), Section 1 (Definition, p. 68).
