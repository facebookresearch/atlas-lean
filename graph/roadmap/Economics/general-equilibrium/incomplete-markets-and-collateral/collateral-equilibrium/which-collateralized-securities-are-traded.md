# Which collateralized securities are traded

Consider the two-state housing economy of [default and crashes in a housing economy](default-and-crashes-in-a-housing-economy.md), with the single mortgage replaced by a finite family of securities $(A^j, c^j)$, all collateralized by one unit of date-0 housing: $c^j = \delta_{0H}$.

**Theorem.** Assume, as the source does (its footnote 8), that no consumer both buys and sells the same security.

1. In every collateral equilibrium, only consumer 2 sells securities, and she sells only securities whose liquidity value to her is the largest among the available securities.
2. If the available securities are mortgages $A^\alpha = (\alpha p_{1F}, \alpha p_{2F}; \delta_{0H})$ with $\alpha \le 4$, and $A^4$ is among them, then $A^4$ is the only one traded. This holds even though it leads to default in equilibrium.

## Depends on

- [Default and crashes in a housing economy](default-and-crashes-in-a-housing-economy.md)
- [Fundamental, collateral and liquidity values](fundamental-collateral-and-liquidity-values.md)

## Proof depends on

- [Fundamental values theorem for collateral equilibrium](fundamental-values-theorem-for-collateral-equilibrium.md)

## Proof sketch

A proof must:

- for part 1, show that consumer 1 never sells. For the comparison, show that exchanging $\epsilon$ shares of one security for another with the same collateral and a larger liquidity value keeps the collateral constraint and strictly raises consumer 2's utility; this uses the financial interiority of her plan;
- for part 2, bound consumer 2's marginal utilities of income, $\mu^2_1 = 1/2$, $\mu^2_2 \le 2/3$ and $\mu^2_0 > 7/6$, and deduce that the liquidity value of $A^\alpha$ strictly increases in $\alpha$ up to $4$;

## Sources

- J. Geanakoplos and W. R. Zame, "Collateral equilibrium, I: a basic framework", *Economic Theory* 56:443–492, 2014, <https://doi.org/10.1007/s00199-013-0797-4>: Section 6, Example 3 (which securities are traded?), pp. 482–485.
