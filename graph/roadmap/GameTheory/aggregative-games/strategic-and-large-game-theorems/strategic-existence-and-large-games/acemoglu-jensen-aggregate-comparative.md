# Acemoglu-Jensen aggregate comparative statics

Acemoglu and Jensen show how entry and positive idiosyncratic shocks change incumbent and affected-player actions in aggregative games with strategic substitutes. The direction of the total aggregate is not determined.

**Setting.** Players $i=1,\dots,I$ choose $s_i\in S_i=[\underline{s}_i,\overline{s}_i]\subset\mathbb{R}$ with $\underline{s}_i<\overline{s}_i$; the aggregate is $Q=\sum_is_i$ and $Q_{-i}=\sum_{j\ne i}s_j$. Payoffs $\pi_i(s_i,Q,t)$ depend on a parameter $t\in\mathcal{T}\subseteq\mathbb{R}$ and are twice continuously differentiable. Let $\Psi_i(s_i,Q,t)=D_{s_i}\pi_i(s_i,Q,t)+D_Q\pi_i(s_i,Q,t)$ be the marginal payoff. Assume: (a) $s_i\mapsto\pi_i(s_i,s_i+Q_{-i},t)$ is pseudoconcave for every $Q_{-i}$ and $t$; (b) strategic substitutes: best replies are nonincreasing in $Q_{-i}$. A change from $t$ to $t'>t$ is a positive shock if it leaves unaffected players' payoffs unchanged and $\Psi_i(s_i,Q,t')\ge\Psi_i(s_i,Q,t)$ for the one affected player.

**Theorem (Acemoglu–Jensen 2013, Theorems 1, 3 and 4; additive aggregate).** Equilibria and extremal equilibrium aggregates exist in the strategic-substitutes setting. A positive shock to a single player weakly raises that player’s smallest and largest equilibrium actions and weakly reduces the associated aggregates of the other players. If an entrant previously fixed at the minimum of its interval becomes strategic, the smallest and largest equilibrium aggregates of the incumbent players weakly decrease.

## Expansion

- Use the backward reply correspondence and the extremal selections in the strategic-substitutes comparison. Compare entry to an increase in a parameter hitting the incumbents’ aggregator. Treat a change in one player’s payoff as an idiosyncratic shock, tracking that player’s action separately from the aggregate of the opponents.

## Depends on

- [Aggregative game](../../aggregative-game.md)
- [Game with strategic substitutes](../../has-strategic-substitutes.md)
- [Equilibrium aggregate](../../is-equilibrium-aggregate.md)

## Proof depends on

- [Aggregate backward reply correspondence](../../aggregate-backward-reply.md)

## Sources

- [Acemoglu, D., and Jensen, M. K. (2013). Aggregate comparative statics. Games and Economic Behavior 81, 27-49](https://doi.org/10.1016/j.geb.2013.03.009)
