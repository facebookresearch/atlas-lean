# Myerson's existence of proper equilibria

Myerson proved that every finite game has a proper equilibrium, a limit of profiles in which costlier mistakes are infinitely less likely, and that proper equilibria are perfect, so they refine Selten's trembling-hand perfection.

**Setting.** Let $G$ be a finite normal-form game with players $N=\{1,\dots,n\}$, nonempty finite pure-strategy sets $S_i$, $S=\prod_iS_i$, payoffs $u_i:S\to\mathbb{R}$ extended multilinearly, $\Sigma_i=\Delta(S_i)$ and $\Sigma=\prod_i\Sigma_i$. A profile $\sigma$ is perfect if there are completely mixed profiles $\sigma^k\to\sigma$ such that each $\sigma_i$ is a best reply to every $\sigma^k_{-i}$.

**Theorem (Myerson 1978).** Every finite normal-form game has at least one proper equilibrium, and every proper equilibrium is perfect, hence a Nash equilibrium:

$$
\emptyset\ne\operatorname{Proper}(G)\subseteq\operatorname{Perfect}(G)\subseteq\operatorname{NE}(G).
$$

For existence, fix $\varepsilon\in(0,1)$, let $m=\max_i|S_i|$, and restrict each player to mixed strategies with $\sigma_i(s_i)\ge\varepsilon^m/m$. The correspondence sending $\sigma$ to the profiles in this set satisfying the $\varepsilon$-proper ranking inequalities against $\sigma$ has nonempty convex compact values and a closed graph, so Kakutani's theorem gives an $\varepsilon$-proper profile; compactness of $\Sigma$ yields a limit as $\varepsilon\to0$. An $\varepsilon$-proper profile puts probability at most $\varepsilon$ on every non-best reply, which gives perfection in the limit.

## Depends on

- [Proper equilibrium](proper-equilibrium.md)

## Proof depends on

None.

## Sources

- [Myerson, R. B. (1978). Refinements of the Nash equilibrium concept. International Journal of Game Theory 7, 73-80](https://doi.org/10.1007/bf01753236)
