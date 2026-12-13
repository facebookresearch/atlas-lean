# Statistical estimation of superhedging prices

This card is about estimating the almost sure superhedging price of a payoff in a one-period market from historical returns, through the superhedging price under the empirical measure, and about its consistency and stability.

## Idea

The superhedging price depends on the return distribution only through its support, as the value at $\mathbf 1$ of the concave envelope of the payoff over the support. Sample points eventually fill the support, so the empirical estimator converges from below, while weak perturbations can change the support, which limits robustness in the classical sense.

## Statements

- [Consistency of the plugin superhedging estimator](consistency-of-the-plugin-superhedging-estimator.md)
- [One-period superhedging price of a return distribution](one-period-superhedging-price-of-a-return-distribution.md)
- [No arbitrage is stable under weak approximation from inside the support](no-arbitrage-is-stable-under-weak-approximation-from-inside.md)
- [Lower semicontinuity of the superhedging price in the model](lower-semicontinuity-of-the-superhedging-price-in-the-model.md)

## Sources

- J. Obłój and J. Wiesel, "Robust estimation of superhedging prices", *The Annals of Statistics* 49(1):508–530, 2021, <https://doi.org/10.1214/20-AOS1966>.
