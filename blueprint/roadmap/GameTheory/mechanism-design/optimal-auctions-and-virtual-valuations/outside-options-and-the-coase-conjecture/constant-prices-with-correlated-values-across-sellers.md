# Constant prices with correlated values across sellers

Modify the [sequential search market](sequential-search-market-with-posted-prices.md) so that each buyer has one of finitely many private types $\theta \in \Theta$, drawn with probability mass function $g$, and his values at different sellers are i.i.d. given $\theta$ with a density $f(\cdot \mid \theta)$, continuous and positive on $[0, \bar v]$, whose hazard rate $f(v \mid \theta)/(1 - F(v \mid \theta))$ is increasing in $v$, assumed here. Suppose each seller's prices depend only on the history at that seller, and that the types of the buyers arriving at each seller have the stationary distribution of buyers who visit sellers until they buy, with probabilities proportional to $g(\theta)/(1 - F(v^*(\theta) \mid \theta))$, assumed here. Then there is a unique equilibrium price $p$, and it solves

$$p \sum_{\theta \in \Theta} \frac{f(v^*(\theta) \mid \theta)}{1 - F(v^*(\theta) \mid \theta)}\, g(\theta) = 1, \qquad v^*(\theta) - p = \delta\, \mathbb{E}_{v \mid \theta}\big[\max\{v - p,\ v^*(\theta) - p\}\big].$$

## Depends on

- [Sequential search market with posted prices](sequential-search-market-with-posted-prices.md)

## Proof depends on

- [Sellers post constant prices in the sequential search market](sellers-post-constant-prices-in-the-sequential-search-market.md)

## Expansion

A good expansion

- shows that each seller's interaction with an arriving buyer is still the durable-good game with outside options, now $\delta w(\theta)$ varying with the type, so that monopoly pricing applies;
- derives the price equation from the seller's first-order condition: with arriving types weighted by $g(\theta)/(1 - F(v^*(\theta) \mid \theta))$, the condition $p \sum_\theta \tilde g(\theta) f(v^*(\theta) \mid \theta)$ $= \sum_\theta \tilde g(\theta)(1 - F(v^*(\theta) \mid \theta))$ for the arriving distribution $\tilde g$ becomes the displayed equation; and
- proves that the system has a unique solution, using that each $v^*(\theta)$ increases with $p$ and the hazard rates increase.

## Sources

- Simon Board and Marek Pycia, "Outside Options and the Failure of the Coase Conjecture", American Economic Review 104(2) (2014), 656–671, doi:10.1257/aer.104.2.656 (author-hosted copy of the published article: http://www.econ.ucla.edu/sboard/papers/coase.pdf), Section II, the extension to correlated values after Proposition 3 (p. 665).
