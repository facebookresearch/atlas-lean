# Existence in single and double private-value auctions

Private-value single-sided and double auctions, including multi-unit demand and supply, possess mixed-strategy Bayesian equilibria; in double auctions some equilibrium involves trade with positive probability whenever gains from trade are possible.

**Setting.** There are finitely many traders, each a buyer or a seller of units of a homogeneous good, with private marginal values for up to finitely many units, nonincreasing for buyers and nondecreasing as marginal costs for sellers, drawn independently across traders from atomless distributions with bounded support in $[0,\infty)$. All values and costs in these supports are admissible offers. The formats are: discriminatory and uniform-price multi-unit auctions run by a seller, and double auctions such as the [k-double auction](k-double-auction-model.md), in which a uniform price is set from the submitted offers. Strategies are distributional (mixed) strategies over bids or asks. Assume that, with positive probability, some buyer's marginal value exceeds some seller's marginal cost.

**Theorem (Jackson and Swinkels 2005).** Each of these auction games has a Bayesian equilibrium in distributional strategies. In the double auctions there is such an equilibrium in which trade occurs with positive probability.

## Expansion

- Approximate each game by games with finite bid grids, which have equilibria by standard fixed-point arguments.
- Pass to the limit of the equilibrium distributional strategies and handle the discontinuities at ties using the private-values structure, so that the limit is an equilibrium of the original game.
- Rule out convergence to the trivial no-trade equilibrium of the double auction by perturbing the approximating games with nonserious traders who guarantee that serious offers are pivotal with positive probability.

## Depends on

- [k-double auction](k-double-auction-model.md)

## Proof depends on

None.

## Sources

- M. O. Jackson and J. M. Swinkels, Existence of Equilibrium in Single and Double Private Value Auctions, Econometrica 73(1) (2005) 93-139: [doi:10.1111/j.1468-0262.2005.00566.x](https://doi.org/10.1111/j.1468-0262.2005.00566.x).
