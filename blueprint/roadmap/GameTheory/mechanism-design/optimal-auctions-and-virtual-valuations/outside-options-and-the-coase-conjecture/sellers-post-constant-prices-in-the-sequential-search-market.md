# Sellers post constant prices in the sequential search market

In the [sequential search market](sequential-search-market-with-posted-prices.md), suppose $f > 0$ on $[0, \bar v)$ and the hazard rate $h = f/(1 - F)$ is nondecreasing on $[0, \bar v)$. Then:

1. there is exactly one pair $(p, v^*)$ with $0 < p < v^* < \bar v$ satisfying (1) $p\, h(v^*) = 1$ and (2) $v^* - p = \delta\, \mathbb{E}_v\big[\max\{v - p,\ v^* - p\}\big]$;
2. in every equilibrium in which buyers' continuation value is positive, every seller charges the constant price $p$ to every arriving buyer, and a buyer buys at the first seller where $v \ge v^*$ and otherwise moves on, so that the continuation value satisfies $\delta w = v^* - p$;
3. this play is supported by an equilibrium.

Price formula (1) balances the loss of a price cut on current customers against the marginal customers it gains among all those who visit.

## Proof sketch

Fix a positive continuation value $w$. A buyer at seller $i$ faces the durable-good game with outside option $\delta w > 0$, so by monopoly pricing he buys or leaves at once and seller $i$ charges a monopoly price for the net value $v - \delta w$ on the equilibrium path; its profit per arriving buyer at price $p_i$ is $p_i\,(1 - F(\delta w + p_i))$. This is log-concave in $p_i$ because $1 - F$ is log-concave under a nondecreasing hazard rate, and it vanishes at the boundary cutoffs, so the optimum is interior and given by the first-order condition $p_i\, h(\delta w + p_i) = 1$, whose left side is strictly increasing in $p_i$ where it is positive; hence the monopoly price is unique, and all sellers, facing the same $w$, charge the same $p$. With $v^* = \delta w + p$, the condition becomes (1), and the definition of $w$ becomes (2). For uniqueness, (2) determines $y = v^* - p \ge 0$ uniquely, as $y - \delta\,\mathbb{E}\max\{v - p, y\}$ has slope at least $1 - \delta$ in $y$, and implicit differentiation gives $dv^*/dp = (1 - \delta)/(1 - \delta F(v^*)) > 0$, so $p\, h(v^*(p))$ is strictly increasing in $p$; it is $0$ at $p = 0$ and tends to infinity as $p \to \bar v$, because a nondecreasing hazard rate with $1 - F(\bar v) = 0$ is unbounded near $\bar v$. Existence follows from the existence part of monopoly pricing applied at every seller with the outside option $\delta w$.

## Depends on

- [Sequential search market with posted prices](sequential-search-market-with-posted-prices.md)

## Proof depends on

- [Monopoly pricing is the essentially unique equilibrium](monopoly-pricing-is-the-essentially-unique-equilibrium.md)

## Sources

- Simon Board and Marek Pycia, "Outside Options and the Failure of the Coase Conjecture", American Economic Review 104(2) (2014), 656–671, doi:10.1257/aer.104.2.656 (author-hosted copy of the published article: http://www.econ.ucla.edu/sboard/papers/coase.pdf), Section II, Proposition 3, equations (1) and (2), and its proof (pp. 664–665).
