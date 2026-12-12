# Efficiency of large double auctions

In large double auctions with private values that may be correlated, every nontrivial equilibrium is nearly efficient: the efficiency loss relative to maximal gains vanishes at rate $1/n^{2-\alpha}$ for every $\alpha>0$.

**Setting.** There are $n$ buyers and $n$ sellers, each with unit demand or unit supply, trading in a double auction such as the [k-double auction](k-double-auction-model.md), with a uniform price determined by the submitted offers. Values are private and may be correlated: conditional on a common state, each trader's value is independent of the others' and has a density on $[0,1]$ bounded above and bounded away from zero, under the regularity conditions of Cripps and Swinkels. An equilibrium is nontrivial if trade occurs in it with positive probability.

**Theorem (Cripps and Swinkels 2006).** For every $\alpha>0$ there is a constant $K_\alpha$ such that, for all $n$, in every nontrivial Bayes-Nash equilibrium the expected gains from trade lost relative to ex post efficient trade, divided by the expected efficient gains, is at most $K_\alpha/n^{2-\alpha}$.

## Expansion

- Show that in any nontrivial equilibrium each trader's offer is pivotal for the price with probability of order at most $n^{-1+\alpha}$, which bounds misreporting.
- Use the conditional independence structure to control the joint distribution of offers near the market-clearing price.
- Combine the misreporting bound with the density of traders near the clearing price to bound the relative efficiency loss by $K_\alpha n^{-(2-\alpha)}$.

## Depends on

- [k-double auction](k-double-auction-model.md)

## Proof depends on

None.

## Sources

- M. W. Cripps and J. M. Swinkels, Efficiency of Large Double Auctions, Econometrica 74(1) (2006) 47-92: [doi:10.1111/j.1468-0262.2006.00649.x](https://doi.org/10.1111/j.1468-0262.2006.00649.x).
