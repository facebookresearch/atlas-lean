# Coase conjecture for a durable-goods monopolist

In the [durable-goods monopoly model](durable-goods-monopoly-model.md) with valuation distribution $F$ on $[\underline v,\bar v]$, the following hold as the period length $z$ tends to zero.

1. (Gap case.) Suppose $\underline v\gt c$ and $F$ satisfies the Lipschitz condition at $\underline v$. For every $z\gt 0$, the buyers' strategies in every subgame-perfect equilibrium are stationary. For every $\varepsilon\gt 0$ there is $\bar z\gt 0$ such that, whenever $z\lt\bar z$, the seller's initial price in every subgame-perfect equilibrium is less than $\underline v+\varepsilon$.

2. (No-gap case.) Suppose $\underline v=c$ and $F$ satisfies the Lipschitz condition at $\underline v$. For every $\varepsilon\gt 0$ there is $\bar z\gt 0$ such that, whenever $z\lt\bar z$, the seller's initial price in every stationary equilibrium is less than $c+\varepsilon$.

As the seller is able to revise her price more and more frequently, she therefore loses essentially all monopoly power: the market opens at a price at most slightly above the lowest valuation $\underline v$, which in the gap case exceeds the cost $c$ and in the no-gap case is the competitive price $c$. This confirms the conjecture of Coase that a durable-goods monopolist who cannot commit to future prices competes against her own future sales.

## Depends on

- [Durable-goods monopoly model](durable-goods-monopoly-model.md)

## Expansion

A proof must show that in a stationary equilibrium the buyers' acceptance rule is a nondecreasing function of valuation that induces a well-defined skimming path of prices, that the seller's continuation problem after any history depends only on the set of remaining buyers, and that a seller who could open with a price bounded away from $\underline v$ would, as the period length shrinks, be undercut by her own subsequent price cuts, which buyers anticipate. In the gap case the argument must use the Lipschitz condition at $\underline v$ to show that the buyers' strategies in every subgame-perfect equilibrium are stationary; in the no-gap case it must use only the stationarity of the buyers' strategies, through a compactness argument over their reservation-price functions as $z\to 0$.

## Sources

- Faruk Gul, Hugo Sonnenschein, and Robert Wilson, "Foundations of dynamic monopoly and the Coase conjecture", *Journal of Economic Theory* 39(1):155–190, 1986, [doi:10.1016/0022-0531(86)90024-4](https://doi.org/10.1016/0022-0531(86)90024-4), Section 3, Theorem 1 and its corollary, with the remark opening Section 4 that all equilibria are stationary for the consumers when valuations are bounded away from the cost (gap case); Section 5, Theorem 3 (no-gap case) and its footnote 14 (the gap case of the price bound).
