# Search prices fall to zero as buyers become patient

Under the assumptions of [constant prices in the sequential search market](sellers-post-constant-prices-in-the-sequential-search-market.md), let $p(\delta)$ be the equilibrium price for the discount factor $\delta$. Then $p(\delta)$ is nonincreasing in $\delta$, and $p(\delta) \to 0$ as $\delta \to 1$: patient buyers make search competitive. The conclusion uses that values are bounded: the hazard rate then tends to infinity near $\bar v$; with unbounded support this need not hold, for example for the exponential distribution, whose hazard rate is constant.

## Proof sketch

From (2), $v^*(p; \delta) - p$ is increasing in $\delta$ for fixed $p$, so the strictly increasing function $p\, h(v^*(p; \delta))$ of $p$ increases with $\delta$ and its root $p(\delta)$ cannot rise. Equation (2) gives $(1 - \delta)(v^* - p) = \delta\, \mathbb{E}(v - v^*)^+$, and $v^* - p \le \bar v$, so $\mathbb{E}(v - v^*)^+ \to 0$ uniformly in $p \ge 0$ and $v^*(p;\delta) \to \bar v$ uniformly, since $x \mapsto \mathbb{E}(v - x)^+$ is continuous and strictly decreasing on $[0, \bar v]$. As the hazard rate is unbounded near $\bar v$, for every $\varepsilon > 0$ and $\delta$ close to $1$, $\varepsilon\, h(v^*(\varepsilon; \delta)) > 1$, so $p(\delta) < \varepsilon$.

## Depends on

- [Sellers post constant prices in the sequential search market](sellers-post-constant-prices-in-the-sequential-search-market.md)

## Proof depends on

None.

## Sources

- Simon Board and Marek Pycia, "Outside Options and the Failure of the Coase Conjecture", American Economic Review 104(2) (2014), 656–671, doi:10.1257/aer.104.2.656 (author-hosted copy of the published article: http://www.econ.ucla.edu/sboard/papers/coase.pdf), Section II, the discussion after Proposition 3 and footnote 10 (p. 665).
