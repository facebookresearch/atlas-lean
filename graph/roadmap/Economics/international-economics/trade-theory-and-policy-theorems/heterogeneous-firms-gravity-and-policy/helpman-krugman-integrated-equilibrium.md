# Helpman-Krugman integrated equilibrium replication

If national endowments lie in the factor-price-equalization set spanned by the integrated world economy's sectoral factor uses, free trade in differentiated and homogeneous goods replicates the integrated equilibrium with equal factor prices, and net factor trade follows the Vanek pattern.

**Setting.** Countries $c=1,\dots,C$ have endowments $V_c\in\mathbb{R}^m_{+}$ of $m$ factors, with $V_w=\sum_cV_c$, as in the [factor-endowment economy](../comparative-advantage-and-factor-trade/competitive-factor-endowment-economy.md). Sectors $k=1,\dots,K$ are either perfectly competitive with constant returns or monopolistically competitive with CES varieties, fixed costs and homothetic cost functions; technologies and homothetic preferences are identical across countries and trade is costless. Assume a continuum of varieties that can be partitioned in arbitrary mass shares, with common factor requirements per active variety within each differentiated sector. If there are finitely many indivisible plants instead, restrict the replication set to feasible plant assignments at the integrated factor prices. The integrated equilibrium is the equilibrium of a single economy endowed with $V_w$, with factor prices $\bar w$ and sectoral factor uses $\bar V_k$, $\sum_k\bar V_k=V_w$. The factor-price-equalization set is

$$
\mathcal{F}=\Big\{(V_c)_{c=1}^C:\ V_c=\sum_{k=1}^K\lambda_{ck}\bar V_k,\ \lambda_{ck}\ge 0,\ \sum_{c=1}^C\lambda_{ck}=1\ \text{for all}\ k\Big\}.
$$

**Theorem (Helpman & Krugman 1985).** If $(V_c)_c\in\mathcal{F}$, there is a free-trade equilibrium in which every country has factor prices $\bar w$, world output, prices and the number of varieties in each sector equal their integrated values, and country $c$ employs the fraction $\lambda_{ck}$ of sector $k$'s integrated factor use. Each country consumes the share $s_c=\bar w\cdot V_c/\bar w\cdot V_w$ of world output, so its net factor content of trade is $V_c-s_cV_w$.

## Expansion

- Allocate to country c the fraction lambda_ck of each sector's integrated factor use and check that full employment holds country by country.
- Show that at factor prices w-bar each country's firms face the integrated goods prices and earn zero profits, with varieties produced in proportion to factor use in differentiated sectors.
- Verify world goods markets clear because world output and demand equal their integrated values under identical homothetic preferences.
- Apply the Vanek factor-content computation with the common techniques to obtain the net factor trade pattern.

## Depends on

- [Competitive constant-returns economy with factor endowments](../comparative-advantage-and-factor-trade/competitive-factor-endowment-economy.md)

## Proof depends on

- [Heckscher-Ohlin-Vanek factor-content theorem](../comparative-advantage-and-factor-trade/hov-factor-content-theorem.md)

## Sources

- [Helpman & Krugman (1985), Market Structure and Foreign Trade, MIT Press (bibliographic record via review)](https://doi.org/10.2307/135294)
