# Variable markup functions

In a [production network with entry and love of variety](production-network-with-entry-and-love-of-variety.md), let industry $k$ contain $M_k$ firms, ignoring integer constraints.

**Theorem.**

1. *(Oligopolistic price competition.)* If each firm chooses its price to maximize profit, taking economy-wide price levels and demand as given, then

    $$\mu_k = \frac{\varepsilon_k M_k - (\varepsilon_k - \sigma)}{(\varepsilon_k - 1)M_k - (\varepsilon_k - \sigma)}.$$

2. *(Cournot competition.)* If each firm chooses its quantity, with no product differentiation within the industry and the same taking as given, then

    $$\mu_k = \frac{\sigma M_k}{\sigma M_k - 1}.$$

In both cases the markup falls toward its competitive value as $M_k$ grows.

## Depends on

- [Production network with entry and love of variety](production-network-with-entry-and-love-of-variety.md)

## Proof depends on

None.

## Proof sketch

A proof must compute the elasticity of demand each firm faces when it accounts for its own effect on its industry's price index:

- in part 1, the firm's share $1/M_k$ of industry sales gives a perceived elasticity $\varepsilon_k - (\varepsilon_k - \sigma)/M_k$;
- in part 2, the inverse elasticity is $1/(\sigma M_k)$.

Then apply the monopoly markup rule $\mu = e/(e - 1)$ for perceived elasticity $e$, and state the conditions ($M_k$ large enough) under which the perceived elasticity exceeds one.

## Sources

- D. R. Baqaee, "Supplement to 'Cascading failures in production networks'", *Econometrica Supplementary Material* 86(5), 2018: Appendix C (variable markups), cases (a) and (b), page 14.
