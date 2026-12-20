# Bernheim-Whinston multimarket contact

When the same firms meet in several markets, incentive constraints can be pooled across markets; this is irrelevant for collusion when markets and firms are identical, but slack in one market can be transferred to support more collusion in another when they differ.

**Setting.** Firms $i=1,\dots,N$ with $N\ge 2$ meet in markets $k=1,\dots,K$ with $K\ge 2$. Stage payoffs are additively separable, $\pi_i=\sum_k\pi_{ik}(a_k)$, where $a_k$ is the action profile in market $k$; there is perfect monitoring and a common discount factor $\delta\in(0,1)$; values are normalized by $1-\delta$. Under single-market contact each market is a separate repeated game; under multimarket contact strategies condition on histories in all markets. Let $v_{ik}$ be the worst subgame-perfect value of firm $i$ in market $k$ played alone.

**Theorem (Bernheim and Whinston 1990).** (a) Irrelevance: if the markets are identical, the firms are identical, and costs are separable across markets, the maximal total symmetric subgame-perfect profit under multimarket contact equals $K$ times the maximal symmetric subgame-perfect profit of one market.

(b) Pooling: a stationary profile $(a_1,\dots,a_K)$ is sustainable under multimarket contact if for every firm $i$

$$
\sum_{k=1}^K\Big[(1-\delta)\sup_{\tilde a_{ik}}\pi_{ik}(\tilde a_{ik},a_{-i,k})+\delta\,v_{ik}\Big]\le\sum_{k=1}^K\pi_{ik}(a_k),
$$

a condition implied by, and generally weaker than, the $K$ market-by-market constraints.

(c) If markets or firms are asymmetric so that at a best single-market profile some constraint binds in a market where collusion is below the joint-profit maximum while another market has slack, and payoffs are continuous in actions, multimarket contact strictly raises the maximal sustainable collusive profit.

## Depends on

None.

## Proof depends on

- [Abreu stick-and-carrot punishments in oligopoly](abreu-oligopoly-extremal-equilibria.md)

## Expansion

- An optimal deviation deviates in every market at once, and playing each market worst equilibrium is a subgame-perfect punishment of the joint game; this gives the pooled sufficient condition (b).
- Summing the single-market constraints gives the pooled one, so single-market sustainability implies multimarket sustainability.
- Under full symmetry, averaging any multimarket equilibrium across the identical markets yields per-market outcomes that are sustainable market by market, giving (a).
- Under asymmetry, shift slack from the slack market to the binding one by continuity to obtain (c).

## Sources

- B. Douglas Bernheim and Michael D. Whinston, Multimarket contact and collusive behavior, RAND Journal of Economics 21(1) (1990), 1-26: [doi:10.2307/2555490](https://doi.org/10.2307/2555490)
