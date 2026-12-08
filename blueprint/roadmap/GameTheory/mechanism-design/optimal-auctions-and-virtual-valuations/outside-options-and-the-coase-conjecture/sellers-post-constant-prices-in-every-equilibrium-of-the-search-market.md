# Sellers post constant prices in every equilibrium of the search market

In the [sequential search market](sequential-search-market-with-posted-prices.md), suppose the density $f$ is positive on $[0, \bar v)$, assumed here, and the hazard rate $f(v)/(1 - F(v))$ is increasing. Then in every equilibrium every seller charges the constant price $p$ to every arriving buyer and buyers use the cutoff $v^*$, where $(p, v^*)$ is the unique solution of equations (1) and (2) of the [version with a positive continuation value](sellers-post-constant-prices-in-the-sequential-search-market.md), and such an equilibrium exists.

## Depends on

- [Sequential search market with posted prices](sequential-search-market-with-posted-prices.md)

## Proof depends on

- [Sellers post constant prices in the sequential search market](sellers-post-constant-prices-in-the-sequential-search-market.md)

## Expansion

The missing step is that buyers' continuation value $w$ is positive in every equilibrium; the version above assumes it. The source's argument: even if all future prices were zero, a seller adds value $v - \delta\max\{v, w\}$ to a buyer when $v > \delta w$, so it can earn a positive profit; with a continuous density it therefore charges a first price below $\bar v$, and the buyer earns a positive expected utility. A good expansion makes this precise for an arbitrary equilibrium, including that $w < \bar v$, whether sellers observe the whole market history or only their own, and then applies the version with a positive continuation value.

## Sources

- Simon Board and Marek Pycia, "Outside Options and the Failure of the Coase Conjecture", American Economic Review 104(2) (2014), 656–671, doi:10.1257/aer.104.2.656 (author-hosted copy of the published article: http://www.econ.ucla.edu/sboard/papers/coase.pdf), Section II, the argument before Proposition 3 and Proposition 3 (p. 664).
