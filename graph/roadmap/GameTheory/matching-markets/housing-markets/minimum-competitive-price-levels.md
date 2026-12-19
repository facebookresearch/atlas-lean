# Fewest competitive price levels

Let $R$ be the number of TTC rounds. For any price
system supporting an allocation, $R$ is at most the number of distinct prices, and the round
prices take exactly $R$ distinct values. For an agent leaving in round $k$, the supporting
prices have at least $k$ distinct values strictly above the price of its endowment, and the
round prices have exactly $k$ such values. That the round prices are positive and support the
TTC allocation is `ttc_unique_competitive`.

## Sources

- L. Shapley and H. Scarf, *On Cores and Indivisibility*, [§6, pp. 30–31](https://rohitvaish.in/data/Papers/%5BShapley,Scarf%5D%20On%20Cores%20and%20Indivisibility.pdf#page=8), for Gale's supporting prices and the possibility of ties across disjoint cycles available at the same stage. The integer normalization, the bound by $R$ distinct prices with equality for the round prices, and the pointwise bounds are proved here.
