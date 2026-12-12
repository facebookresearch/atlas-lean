# Model free pathwise Itô integration

This card is about stochastic integration without a probability model: continuous price paths are weighted by the cheapest pathwise superhedging price, and stochastic integrals of càdlàg adapted integrands are built for typical price paths.

## Idea

The superhedging price of indicators is an outer measure on continuous paths. Its null sets are exactly the sets on which infinite profit can be made with bounded risk, and they are null under every local martingale model and every model without arbitrage of the first kind. A pathwise exponential bound for integrals of step functions, controlled by the quadratic variation of the path, makes the elementary integral continuous for a topology induced by this outer measure and extends it to càdlàg adapted integrands.

## Statements

- [Model free Itô integral of càdlàg adapted integrands](model-free-ito-integral-of-cadlag-integrands.md)
- [Superhedging outer measure on price paths](superhedging-outer-measure-on-price-paths.md)
- [The superhedging price of indicators is an outer measure](superhedging-price-is-an-outer-measure.md)
- [Null sets of price paths allow infinite profit with bounded risk](null-sets-of-price-paths-allow-infinite-profit.md)
- [Null sets of price paths are null under local martingale and NA1 models](null-sets-are-null-under-local-martingale-and-na1-models.md)
- [Model free Itô isometry for step functions](model-free-ito-isometry-for-step-functions.md)

## Sources

- N. Perkowski and D. J. Prömel, "Pathwise stochastic integrals for model free finance", *Bernoulli* 22(4):2486–2520, 2016, <https://doi.org/10.3150/15-BEJ735>.
