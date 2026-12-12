# Bala–Goyal learning from neighbours

In a connected society where myopic Bayesian agents learn from their own and their neighbours' experiences, all agents' long-run payoffs coincide almost surely, so learning from neighbours produces payoff conformism.

**Setting.** A finite set $N$ of agents is linked by a connected undirected graph with neighbourhoods $N_i$. There are a finite action set $S$ and a finite set $\Theta$ of states with true state $\theta^\circ$. Playing $s$ yields an outcome $y$ drawn, independently across agents and periods, from a density $\phi(y;s,\theta)$ whose support does not depend on $\theta$, and a bounded reward $r(s,y)$. Agent $i$ holds a prior $\mu_{i,1}$ with full support on $\Theta$. In each period $t$, agent $i$ chooses $s_{i,t}\in\arg\max_s\int r(s,y)\,\phi(y;s,\mu_{i,t})\,dy$ by a fixed tie-breaking rule, observes the actions and outcomes of itself and its neighbours, and updates $\mu_{i,t+1}$ by Bayes' rule. Let $U_{i,t}$ be agent $i$'s maximised expected reward at $\mu_{i,t}$.

**Theorem (Bala and Goyal 1998).** With probability one, the limits $U_i^\infty=\lim_{t\to\infty}U_{i,t}$ exist for every agent and

$$
U_i^\infty=U_j^\infty\qquad\text{for all}\ i,j\in N .
$$

**Remark.** When distinct actions have distinct expected rewards under every limit belief, all agents eventually choose the same action.

## Expansion

- Each agent's beliefs are a bounded martingale under its own subjective mixture and so converge almost surely under it; since its prior gives the true state positive weight, they converge almost surely under $\theta^\circ$ too, where they need not be a martingale. Limit actions are optimal for the limit beliefs.
- Any action a neighbour plays infinitely often is observed infinitely often, so its expected reward is learned correctly by the law of large numbers.
- Hence each agent's limit payoff is at least each neighbour's, and connectedness propagates the inequality around the graph to equality.

## Depends on

None.

## Proof depends on

None.

## Sources

- Bala, V. and Goyal, S. (1998). Learning from neighbours. Review of Economic Studies 65(3), 595–621. [doi:10.1111/1467-937x.00059](https://doi.org/10.1111/1467-937x.00059)
