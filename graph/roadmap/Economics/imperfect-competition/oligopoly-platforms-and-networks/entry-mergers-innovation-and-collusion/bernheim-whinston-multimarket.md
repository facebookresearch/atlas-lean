# Bernheim-Whinston multimarket contact

When the same firms meet in several markets, incentive constraints can be pooled across markets; this is irrelevant for collusion when markets and firms are identical and play is the same in every market, but slack in one market can be transferred to support more collusion in another when they differ.

**Setting.** Firms $i=1,\dots,N$ with $N\ge 2$ meet in markets $k=1,\dots,K$ with $K\ge 2$. Stage payoffs are additively separable, $\pi_i=\sum_k\pi_{ik}(a_k)$, where $a_k$ is the action profile in market $k$; there is perfect monitoring and a common discount factor $\delta\in(0,1)$; values are normalized by $1-\delta$. Under single-market contact each market is a separate repeated game; under multimarket contact strategies condition on histories in all markets. Let $v_{ik}$ be the worst subgame-perfect value of firm $i$ in market $k$ played alone, assumed to be attained.

**Theorem (Bernheim and Whinston 1990).** (a) Irrelevance: let the markets be identical, the firms identical and costs separable across markets, and suppose that a firm's worst subgame-perfect value under multimarket contact is $K$ times its worst value $v$ in one market (for example because the stage game has an equilibrium at the minimax payoff). Among symmetric paths on which play is the same in every market, the maximal total subgame-perfect profit under multimarket contact then equals $K$ times the maximal symmetric subgame-perfect profit of one market.

The restriction to the same play in every market is needed. For two firms with symmetric stage payoffs given by the row matrix $\begin{pmatrix}2&-3&-3\\0&1&0\\4.5&0&0\end{pmatrix}$ and $\delta=\tfrac13$, one market supports at most $1$ per firm. In five such markets, the first pair of actions in one market and the middle pair in the other four, with the last pair everywhere after any deviation, give each firm $6>5$: a deviation gains $2.5$ now and loses $3$ later.

(b) Pooling: a stationary profile $(a_1,\dots,a_K)$ is sustainable under multimarket contact if for every firm $i$

$$
\sum_{k=1}^K\Big[(1-\delta)\sup_{\tilde a_{ik}}\pi_{ik}(\tilde a_{ik},a_{-i,k})+\delta\,v_{ik}\Big]\le\sum_{k=1}^K\pi_{ik}(a_k),
$$

a condition implied by, and generally weaker than, the $K$ market-by-market constraints.

(c) Let $(a_1,\dots,a_K)$ have the highest joint profit among the stationary profiles that satisfy the market-by-market constraints. Suppose that some constraint binds in a market $k$ where collusion is below the joint-profit maximum, that every firm whose constraint binds there has slack in another market, and that arbitrarily small feasible changes of actions in market $k$ raise joint profit. Suppose also that each firm's payoff in market $k$ and its supremum deviation payoff there are continuous at the profile, as they are for continuous payoffs on compact action sets. Then multimarket contact strictly raises the collusive profit that stationary profiles can sustain: some stationary profile with larger joint profit satisfies the condition in (b). (Slack of other firms does not help, and continuity alone says nothing when the action sets are discrete. On unbounded action sets continuous payoffs are not enough either, because the supremum deviation payoff can jump.)

## Depends on

None.

## Proof depends on

- [Abreu stick-and-carrot punishments in oligopoly](abreu-oligopoly-extremal-equilibria.md)

## Expansion

- The joint supremum of deviation payoffs is the sum of the suprema of its market components, and playing each market worst equilibrium is a subgame-perfect punishment of the joint game; this gives the pooled sufficient condition (b).
- Summing the single-market constraints gives the pooled one, so single-market sustainability implies multimarket sustainability.
- Under full symmetry the pooled constraint is a sum of $K$ copies of one market's constraint. For (a), show that a best outcome is sustainable market by market. Averaging an equilibrium across the markets does not show this by itself, since the equilibrium payoffs of one market need not form a convex set.
- Under asymmetry, shift slack from the slack market to the binding one to obtain (c). Every firm's pooled constraint is slack: a firm whose constraint binds in market $k$ has slack in another market, and any other firm has slack in market $k$ itself. The pooled slack is continuous in the actions of market $k$, so after a small enough change there that raises joint profit the constraints of (b) still hold.

## Sources

- B. Douglas Bernheim and Michael D. Whinston, Multimarket contact and collusive behavior, RAND Journal of Economics 21(1) (1990), 1-26: [doi:10.2307/2555490](https://doi.org/10.2307/2555490)
