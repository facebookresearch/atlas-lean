# Kreps–Scheinkman Theorem: Capacity Precommitment and Bertrand Competition Yield Cournot

When firms first commit to capacities and then compete in prices, the outcome is the Cournot outcome.

## Statement

In the [capacity-then-price duopoly](capacity-collusion-search-oligopoly-models.md), the Cournot equilibrium with cost $b$ exists and is unique, and every subgame-perfect equilibrium has the same outcome: both firms install their Cournot quantities and charge the market-clearing price,

$$(\bar x_1,\bar x_2)=(x^C_1,x^C_2),\qquad p_1=p_2=P(x^C_1+x^C_2).$$

Each firm sells its whole capacity and earns its Cournot profit.

## Depends on

- [Capacity, Collusion, and Search Oligopoly Models](capacity-collusion-search-oligopoly-models.md)
- [Cournot duopoly equilibrium](../cournot-duopoly/is-cournot-nash.md)
- [Bertrand duopoly equilibrium](../bertrand-duopoly/is-bertrand-nash.md)

## Proof depends on

- [Capacity, Collusion, and Search Oligopoly Models](capacity-collusion-search-oligopoly-models.md)
- [Cournot duopoly equilibrium](../cournot-duopoly/is-cournot-nash.md)

## Expansion

1. **Zero-cost reaction.** Let $r(x)=\arg\max_{z\ge0}zP(z+x)$, the best response to rival output $x$ at zero cost, and $R(x)=r(x)P(r(x)+x)$. Concavity of $P$ makes $r$ single-valued and nonincreasing.
2. **Pure price subgames.** If $\bar x_1\le r(\bar x_2)$ and $\bar x_2\le r(\bar x_1)$, the unique stage-2 equilibrium has $p_1=p_2=P(\bar x_1+\bar x_2)$: undercutting sells nothing extra, and raising the price lowers revenue.
3. **Mixed price subgames.** Otherwise stage 2 has no pure equilibrium. The price game has a continuum of strategies, so the finite-game existence theorem does not apply; a mixed equilibrium is constructed explicitly, as in Kreps and Scheinkman's Lemma 6. If $\bar x_i\ge\bar x_j$ and $\bar x_i\gt r(\bar x_j)$, firm $i$'s equilibrium expected revenue is $R(\bar x_j)$, its revenue from best-responding to the smaller capacity, and firm $j$'s revenue is determined by the bottom of the common price support.
4. **Reduced capacity game.** Steps 2 and 3 give stage-1 payoffs. Since $b'\gt 0$, a capacity above $r$ of the rival's capacity raises cost without raising revenue, so equilibrium capacities lie in the pure region of step 2, where payoffs equal Cournot payoffs $\bar x_iP(\bar x_1+\bar x_2)-b(\bar x_i)$. Concavity of $P$ and convexity of $b$ give a unique Cournot equilibrium, hence a unique outcome.

## Sources

- David M. Kreps and José A. Scheinkman, "Quantity Precommitment and Bertrand Competition Yield Cournot Outcomes", *The Bell Journal of Economics* 14(2):326–337, 1983, [doi:10.2307/3003636](https://doi.org/10.2307/3003636).
