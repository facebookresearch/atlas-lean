# Bisin-Gottardi efficient competitive equilibria with adverse selection

In Rothschild-Stiglitz insurance economies, adding competitive markets for consumption rights to type-designated contracts restores existence and efficiency: equilibria exist and are incentive efficient, since rights prices internalize the incentive externality.

**Setting.** A continuum of agents has types $h=1,\dots,H$ with masses $\lambda_h>0$, $\sum_h\lambda_h=1$. Each agent has wealth $w$ and suffers a loss $d\in(0,w)$ with probability $\pi_h$, where $0<\pi_1<\dots<\pi_H<1$, independently across agents. Utility is $(1-\pi_h)u(c^N)+\pi_hu(c^L)$ with $u$ strictly increasing, strictly concave and continuous. An allocation $(c_h)=(c_h^N,c_h^L)$ is incentive compatible if each type weakly prefers its own bundle to every other type's bundle under its own probabilities, and feasible if

$$
\sum_{h=1}^H\lambda_h\big[(1-\pi_h)(c_h^N-w)+\pi_h(c_h^L-w+d)\big]\le 0.
$$

It is incentive efficient if no feasible incentive-compatible allocation makes every type weakly and some type strictly better off. In the market structure of the source, contracts are designated for types and their purchase requires consumption rights, which are traded at competitive prices.

**Theorem (Bisin and Gottardi 2006).** A competitive equilibrium with markets for consumption rights exists, and every such equilibrium allocation is incentive efficient.

## Expansion

- Model each contract designated for type $h$ as requiring rights that agents of other types must buy to trade it, making incentive constraints price-mediated.
- Show equilibrium existence by a fixed-point argument on contract and rights prices, using convexity from the law of large numbers.
- Prove the first welfare theorem: a Pareto-improving incentive-compatible allocation would be profitable at equilibrium contract and rights prices.
- Relate equilibrium rights prices to Lagrange multipliers of incentive constraints in the planner problem.

## Depends on

None.

## Proof depends on

None.

## Sources

- Bisin, A. and Gottardi, P. (2006). [Efficient competitive equilibria with adverse selection, *Journal of Political Economy* 114, 485-516](https://doi.org/10.1086/503754).
