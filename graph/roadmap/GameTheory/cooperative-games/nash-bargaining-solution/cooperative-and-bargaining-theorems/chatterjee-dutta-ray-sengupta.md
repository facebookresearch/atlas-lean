# Chatterjee-Dutta-Ray-Sengupta noncooperative coalitional bargaining

Chatterjee, Dutta, Ray and Sengupta modeled coalition formation as sequential offers with discounting. Efficient stationary equilibrium payoffs approach the core. Under strict convexity an efficient stationary equilibrium exists for sufficiently patient players, and its payoff vector converges to the Dutta–Ray egalitarian allocation.

**Setting.** A TU game $(N,v)$, $|N|\ge 2$, is strictly superadditive. Bargaining follows a fixed protocol (an order of proposers): a proposer names a coalition $S$ containing herself and a division of $v(S)$; members respond in order; if all accept, $S$ leaves with that division and the game continues among the rest; the first rejector becomes the next proposer. Payoffs are discounted by $\delta\in(0,1)$ per period. Equilibria are stationary subgame perfect equilibria; such an equilibrium is efficient if the grand coalition forms immediately.

**Theorem (Chatterjee, Dutta, Ray and Sengupta 1993).**

- Delay can occur in stationary equilibrium for $\delta$ close to $1$. Inefficient subcoalitions can form, for some or for all proposer orders in the respective examples.
- Efficient stationary equilibrium payoff vectors converge, as $\delta\to 1$, to a point of the core of $(N,v)$.
- If $v$ is strictly convex, then for all $\delta$ sufficiently close to $1$ there is an efficient stationary equilibrium payoff vector, and it converges as $\delta\to 1$ to the egalitarian allocation of Dutta and Ray.

## Depends on

None.

## Proof depends on

None.

## Expansion

- In a stationary equilibrium, acceptance thresholds are discounted continuation values, so a proposer forming $S$ pays responders their discounted values and keeps the residual.
- If the grand coalition forms immediately, any coalition $S$ with $v(S)$ above the limit payoffs of its members could be profitably proposed, so limit payoffs satisfy the core inequalities.
- For strictly convex games, construct proposals following the Dutta-Ray recursion that peels off coalitions with the highest average worth, verify the equilibrium conditions for $\delta$ near $1$, and pass to the limit.

## Sources

- Chatterjee, K., Dutta, B., Ray, D., and Sengupta, K. (1993). A noncooperative theory of coalitional bargaining. Review of Economic Studies 60, 463-477. [doi:10.2307/2298067](https://doi.org/10.2307/2298067)
