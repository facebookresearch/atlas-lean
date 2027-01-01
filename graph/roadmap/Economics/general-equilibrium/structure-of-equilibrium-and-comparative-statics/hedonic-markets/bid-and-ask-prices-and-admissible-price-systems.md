# Bid and ask prices and admissible price systems

In a [hedonic market](hedonic-market.md) with types $X$, $Y$, qualities $Z_0$ and $Z=Z_0\cup\{\emptyset_d,\emptyset_s\}$:

The *highest bid price* is $b(z) = \max_{x \in X} u(x, z)$ and the *lowest ask price* is $a(z) = \min_{y \in Y} v(y, z)$; a quality $z$ is *marketable* if $a(z) \le b(z)$, and a [price system](price-system-demand-and-supply.md) $p$ is *admissible* if $a(z) \le p(z) \le b(z)$ for every marketable $z$.

If $X$ and $Y$ are nonempty, the maximum and the minimum exist, since $X$ and $Y$ are compact and $u$ and $v$ are continuous in the type (`exists_utility_eq_highestBid` and `exists_cost_eq_lowestAsk` in `Domains/Economics/Market/HedonicMarket.lean`). For empty $X$ put $b(z)=0$, and for empty $Y$ put $a(z)=0$, as in the formal definitions `highestBid` and `lowestAsk` there.

## Depends on

- [Hedonic market](hedonic-market.md)
- [Price system, demand and supply in a hedonic market](price-system-demand-and-supply.md)

## Proof depends on

None.

## Sources

- I. Ekeland, "Existence, uniqueness and efficiency of equilibrium in hedonic markets with multidimensional types", *Economic Theory* 42:275–315, 2010, <https://doi.org/10.1007/s00199-008-0427-8>: Section 2.2, Definition 1, and Section 2.4, Definitions 6 and 7.
