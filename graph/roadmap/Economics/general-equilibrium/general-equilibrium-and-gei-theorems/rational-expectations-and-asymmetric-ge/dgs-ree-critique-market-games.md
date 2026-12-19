# Dubey-Geanakoplos-Shubik critique of REE

When prices are formed from traders' bids and offers in a strategic market game, strategies can depend only on private information, and the fully revealing rational expectations outcome is in general not the outcome of any Nash equilibrium.

**Setting.** Consider a finite-state exchange economy with $L\ge 2$ commodities, finitely many traders and private information partitions $\mathcal{F}_i$, as in Radner's revealing-equilibrium theorem. In the Shapley-Shubik trading-post game each trader $i$, in each state, bids $b_{i\ell}\ge 0$ of a fiat money and offers $q_{i\ell}\in[0,e_{i\ell}]$ of good $\ell$; strategies are $\mathcal{F}_i$-measurable. Post $\ell$ forms the price

$$
p_\ell=\frac{\sum_ib_{i\ell}}{\sum_iq_{i\ell}}\qquad\text{when }\sum_iq_{i\ell}>0,
$$

and a trader receives $b_{i\ell}/p_\ell$ units of good $\ell$ and $p_\ell q_{i\ell}$ units of money; posts with zero offers or zero bids are inactive and return bids and offers. Following the source, a small exogenous bid and offer at every post keeps all posts active. Equilibrium is Bayesian Nash equilibrium in measurable strategies.

**Theorem (Dubey, Geanakoplos and Shubik 1987).** (i) The game has a Bayesian Nash equilibrium. (ii) There are economies satisfying the hypotheses of Radner's generic theorem whose fully revealing rational expectations equilibrium allocation is not the outcome of any Bayesian Nash equilibrium of the market game; in equilibrium, prices need not reveal private information.

## Expansion

- Prove existence of Bayesian Nash equilibrium using continuity of payoffs ensured by the exogenous bids and offers, and a fixed point on measurable strategy profiles.
- Distinguish an agent's measurable bids and offers from realized net trades, which also depend on aggregate bids and offers through the trading-post prices. Derive the source's nonimplementation restriction from the game form and Bayesian optimality, not from measurability of realized trades.
- Construct an economy where implementing the REE allocation would require some trader's strategy to vary across states she cannot distinguish.
- Conclude that informational revelation through prices requires trades that the strategic mechanism cannot generate.

## Depends on

- [Radner generic existence of revealing REE](radner-generic-revealing-ree.md)

## Proof depends on

None.

## Sources

- Dubey, P., Geanakoplos, J. and Shubik, M. (1987). [The revelation of information in strategic market games: a critique of rational expectations equilibrium, *Journal of Mathematical Economics* 16, 105-137](https://doi.org/10.1016/0304-4068(87)90002-4).
