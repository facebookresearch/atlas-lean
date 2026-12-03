# Which collateralized securities are traded

Consider the two-state housing economy of [default and crashes in a housing economy](default-and-crashes-in-a-housing-economy.md), with the single mortgage replaced by a finite family of securities $(A^j, c^j)$, all collateralized by one unit of date-0 housing: $c^j = \delta_{0H}$.

**Theorem.**

1. In every collateral equilibrium, only consumer 2 sells securities, and she sells only securities whose liquidity value to her is the largest among the available securities.
2. If the available securities are mortgages $A^\alpha = (\alpha p_{1F}, \alpha p_{2F}; \delta_{0H})$, and $A^4$ is among them, then $A^4$ is the only one traded. This holds even though it leads to default in equilibrium.
3. If the available securities include every security that delivers $4$ in state 1 and $3$ in state 2, then only such securities are traded. Equilibrium commodity prices and consumptions then coincide with those of the economy in which only $A^4$ is traded, and securities that deliver in only one state are not traded.

## Depends on

- [Default and crashes in a housing economy](default-and-crashes-in-a-housing-economy.md)
- [Fundamental, collateral and liquidity values](fundamental-collateral-and-liquidity-values.md)

## Proof depends on

- [Fundamental values theorem for collateral equilibrium](fundamental-values-theorem-for-collateral-equilibrium.md)

## Proof sketch

A proof must:

- for part 1, show that consumer 1 never sells. For the comparison, show that exchanging $\epsilon$ shares of one security for another with the same collateral and a larger liquidity value keeps the collateral constraint and strictly raises consumer 2's utility; this uses the financial interiority of her plan;
- for part 2, bound consumer 2's marginal utilities of income, $\mu^2_1 = 1/2$, $\mu^2_2 \le 2/3$ and $\mu^2_0 > 7/6$, and deduce that the liquidity value of $A^\alpha$ strictly increases in $\alpha$ up to $4$;
- for part 3, show that a traded security delivering less than $4$ in state 1 is beaten by one that delivers $4$ there, and determine the state-2 delivery $3$. This uses the equilibrium equations for a security delivering $4$ and $\beta$, and the bound $\mu^2_0 > 10/7$ for $\beta \in [5/2, 3)$;
- state what "all possible securities are offered" means when the family must be finite. The source assumes a finite family and says that conceptually all possible securities might be offered.

## Sources

- J. Geanakoplos and W. R. Zame, "Collateral equilibrium, I: a basic framework", *Economic Theory* 56:443–492, 2014, <https://doi.org/10.1007/s00199-013-0797-4>: Section 6, Example 3 (which securities are traded?), pp. 482–485.
