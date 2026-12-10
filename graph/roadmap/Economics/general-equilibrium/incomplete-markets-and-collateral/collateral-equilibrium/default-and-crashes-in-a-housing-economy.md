# Default and crashes in a housing economy

Consider an [economy with collateralized securities](economy-with-collateralized-securities.md) with two states at date 1 and two goods: food $F$, which is perishable, and housing $H$, which is perfectly durable. Write bundles as $(x_{0F}, x_{0H}; x_{1F}, x_{1H}; x_{2F}, x_{2H})$. There are two consumers:

- consumer 1: $e^1 = (29/2, 1; 9, 0; 9, 0)$ and

    $$u_1 = x_{0F} + x_{0H} + \tfrac12(x_{1F} + x_{1H}) + \tfrac12(x_{2F} + 3x_{2H});$$

- consumer 2: $e^2 = (7/2, 0; 9, 0; 5/2, 0)$ and

    $$u_2 = \log x_{0F} + 4x_{0H} + \tfrac12(x_{1F} + 4x_{1H}) + \tfrac12(x_{2F} + 4x_{2H}).$$

A single security, the mortgage $A^\alpha = (\alpha p_{1F}, \alpha p_{2F}; \delta_{0H})$, promises the value of $\alpha$ units of food in each state and is collateralized by one unit of date-0 housing, with $\alpha \in [0, 4]$. Normalize the price of food to $1$ in every spot.

**Theorem.** Assume, as the source does (its footnote 8), that no consumer both buys and sells the security. Then for every $\alpha \in [0, 4]$ with $\alpha \ne 5/2$, the economy has a unique collateral equilibrium. Depending on $\alpha$:

- (I) $\alpha \in [0, 2)$: both consumers hold date-0 housing, consumer 2 borrows as much as she can and repays in both states, and $p_{0H} = 5$; $p_{1H} = p_{2H} = 4$;
- (II) $\alpha \in [2, 5/2)$: consumer 2 holds all the date-0 housing, borrows as much as she can, repays in both states, and keeps all the housing at date 1; $p_{1H} = p_{2H} = 4$;
- (III) $\alpha \in (5/2, 3]$: consumer 2 holds all the date-0 housing, borrows as much as she can, and repays in both states but does not keep all the housing at date 1; $p_{1H} = 4$, $p_{2H} = 3$;
- (IV) $\alpha \in (3, 4]$: consumer 2 holds all the date-0 housing, borrows as much as she can, and defaults in state 2; $p_{1H} = 4$, $p_{2H} = 3$. Her delivery is the value of the collateral, which is less than the promise.

At $\alpha = 5/2$, equilibrium prices and consumptions are indeterminate.

So as $\alpha$ rises past $5/2$, the state-2 price of housing falls from $4$ to $3$: the source calls this a crash.

## Depends on

- [Economy with collateralized securities](economy-with-collateralized-securities.md)

## Proof depends on

- [Collateral equilibria of a housing economy](collateral-equilibria-of-a-housing-economy.md)

## Proof sketch

A proof must:

- adapt the parameter-independent facts of [collateral equilibria of a housing economy](collateral-equilibria-of-a-housing-economy.md) to two states, and derive the state prices of housing in each region;
- in each region, solve consumer 2's first-order conditions on the leveraged purchase of housing together with the budget equations, with deliveries $\min\{\alpha, p_{2H}\}$ in state 2 in region IV;
- prove uniqueness in each region, and describe the set of equilibria at $\alpha = 5/2$.

The source also discusses how housing prices and welfare change across the regions; this page does not state those comparisons.

## Sources

- J. Geanakoplos and W. R. Zame, "Collateral equilibrium, I: a basic framework", *Economic Theory* 56:443–492, 2014, <https://doi.org/10.1007/s00199-013-0797-4>: Section 6, Example 2 (default and crashes), Regions I–IV, pp. 476–482.
