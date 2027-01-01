# Rey-Stiglitz exclusive territories soften competition

When competing manufacturers sell through retailers, granting retailers exclusive territories removes intrabrand competition and makes each manufacturer's perceived demand less elastic, provided that a retailer raises its price when the rival brand's price rises. This raises retail prices and manufacturers' profits, with wholesale prices above cost, possibly at the expense of welfare.

**Setting.** Two manufacturers produce differentiated substitutes at constant unit cost and sell through retailers using two-part tariffs. Under intrabrand competition, several identical retailers of each brand compete in prices, so retail price equals wholesale price. Under exclusive territories, each brand's retailer is a local monopolist for that brand. Demand $D_i(p_i,p_j)$ is symmetric and smooth, with $\partial D_i/\partial p_i<0<\partial D_i/\partial p_j$, and equilibria are symmetric, unique and interior. Write $c$ for unit cost, $\Pi(p_i,p_j)=(p_i-c)D_i(p_i,p_j)$ for the joint profit of brand $i$ and its retailers, $\Pi_1,\Pi_2$ for its partial derivatives and $p^0$ for the retail price under intrabrand competition. Assume that

- retail prices are strategic complements with a strictly positive cross response at the relevant prices: in the equilibrium under exclusive territories the best reply of a brand's retailer to the other brand's price has slope $\rho\in(0,1)$;
- each manufacturer's problem is concave, $\Pi_1(p,p)$ is positive for $p<p^0$ and negative for $p>p^0$, and $\Pi(p,p)$ is single-peaked in $p$.

Strictly increasing replies alone are not enough: if the slope is $0$ at the equilibrium, exclusive territories change neither prices nor profits.

**Theorem (Rey and Stiglitz 1995), under these assumptions.** Compared with intrabrand competition, exclusive territories:

- give equilibrium wholesale prices above unit cost, not necessarily above their level under intrabrand competition, and raise retail prices;
- raise manufacturers' profits, with retail profits recovered through franchise fees;
- may lower consumer surplus and total welfare.

**Linear demand.** For $c=0$ and $D_i=1-p_i+ap_j$ with $0<a<\frac14$, retail prices in $[0,1]$ and wholesale prices in $[0,0.7]$, the retail price is $\frac1{2-a}$ under intrabrand competition and $p^E=\frac1{2-a-a^2/2}$ under exclusive territories, where the wholesale price is $\frac{a^2}2p^E$. A manufacturer's profit rises from $\frac1{(2-a)^2}$ to $\big(1-\frac{a^2}2\big)(p^E)^2$, and consumer surplus and total welfare fall.

## Depends on

- [Upstream-downstream vertical chain](vertical-chain-model.md)

## Proof depends on

- [Differentiated Bertrand game](../oligopoly-and-product-differentiation/differentiated-bertrand-game.md)

## Expansion

- Under intrabrand competition, retail price equals wholesale price, so manufacturers play a differentiated Bertrand game in wholesale prices.
- Under exclusive territories, a wholesale price increase raises the retailer's price and induces the rival retailer to raise its price, by the positive cross response. How much of the increase the retailer absorbs depends on the demand system. With the franchise fee, manufacturer $i$ earns $\Pi(p_i,p_j)$ and moves $p_i$ along the rival retailer's reply, so at the equilibrium price $p^E$ one has $\Pi_1+\rho\,\Pi_2=0$ with $\Pi_2>0$.
- This makes each manufacturer's perceived demand less elastic, raising equilibrium retail prices: $\Pi_1(p^E,p^E)<0$ gives $p^E>p^0$. By the retailer's first-order condition $\Pi_1$ equals the wholesale markup times $\partial D_i/\partial p_i$, so the wholesale price is above cost.
- Franchise fees let manufacturers capture the higher retail profits. At $p^E$ the derivative $\Pi_1+\Pi_2=(1-\rho)\Pi_2$ of $\Pi(p,p)$ is positive, so this profit is higher at $p^E$ than at $p^0$. Welfare effects depend on the price increase.

## Sources

- Patrick Rey and Joseph Stiglitz, The role of exclusive territories in producers' competition, RAND Journal of Economics 26(3) (1995), 431-451: [doi:10.2307/2555997](https://doi.org/10.2307/2555997)
