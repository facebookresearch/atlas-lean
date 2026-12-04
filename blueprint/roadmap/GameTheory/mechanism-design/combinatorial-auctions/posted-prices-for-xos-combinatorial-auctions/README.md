# Posted prices for XOS combinatorial auctions

For buyers with fractionally subadditive (XOS) valuations drawn independently, posting item prices equal to half of each item's expected contribution to the welfare of any allocation algorithm, and letting buyers arrive in any order and buy their favorite bundles, achieves at least half of that algorithm's expected welfare. The resulting mechanism is dominant-strategy truthful and needs only polynomially many samples and queries.

## Idea

Prices set at half the expected contribution balance two losses: an item sold early earns its price as revenue, and an item left unsold leaves a buyer who values it at its contribution enough surplus to buy it. Independence lets each buyer imagine a fresh draw of the others' valuations when bounding its own utility.

## Statements

- [Posted prices approximate Bayesian welfare for XOS buyers](posted-prices-approximate-bayesian-welfare-for-xos-buyers.md)
- [XOS valuations and additive representatives](xos-valuations-and-additive-representatives.md)
- [Sequential posted-price mechanisms](sequential-posted-price-mechanisms.md)
- [Item welfare contributions](item-welfare-contributions.md)
- [Half of the expected item contributions are balanced prices](half-of-the-expected-item-contributions-are-balanced-prices.md)

## Sources

- Michal Feldman, Nick Gravin and Brendan Lucier, "Combinatorial Auctions via Posted Prices", Proceedings of the 26th Annual ACM-SIAM Symposium on Discrete Algorithms (SODA 2015), 123–135, doi:10.1137/1.9781611973730.10, Sections 2–3 and the Appendix.
