# Novshek free-entry Cournot convergence to competition

Novshek shows that Cournot competition with free entry approximates perfect competition when firms are small: equilibria exist once efficient scale is small relative to demand, and price converges to minimum average cost as that scale shrinks.

**Setting.** Inverse demand $P$ is continuous and nonincreasing on $[0,\infty)$, with $P(Q)=0$ for $Q$ large and $P$ twice continuously differentiable and strictly decreasing where positive. A base cost function $C$ has $C(0)=0$ and average cost $C(q)/q$ with a unique minimum value $m^*>0$ at $q=1$, and $P(0)>m^*$. For a scale parameter $\varepsilon>0$, every potential firm has cost $C_\varepsilon(q)=\varepsilon\,C(q/\varepsilon)$, so efficient scale is $\varepsilon$ and minimum average cost is $m^*$. Let $Q^*=\max\{Q:P(Q)\ge m^*\}$ be competitive output.

**Definition (free-entry Cournot equilibrium).** A number $n$ of active firms and outputs $q_1,\dots,q_n>0$ form a free-entry Cournot equilibrium if the outputs are a Cournot equilibrium of the $n$-firm game and no additional firm can earn positive profit by entering against them.

**Theorem (Novshek 1980).** There is $\bar\varepsilon>0$ such that for every $\varepsilon\in(0,\bar\varepsilon)$ a free-entry Cournot equilibrium exists. Moreover, as $\varepsilon\to 0$, the price of every free-entry Cournot equilibrium converges to $m^*$ and total output converges to $Q^*$.

## Expansion

- Use the scaling to reduce to a fixed market with firms of size $\varepsilon$, and construct backward reply functions in aggregate output as in the existence argument for Cournot games.
- Show that for small $\varepsilon$ the aggregate backward reply with free entry has a fixed point at which the marginal entrant earns nonpositive profit.
- Bound price above $m^*$ by the zero-profit condition and below by the entry condition, both within a margin vanishing with $\varepsilon$.
- Conclude convergence of price to $m^*$ and output to $Q^*$.

## Depends on

- [n-firm Cournot game with general demand](cournot-game-general-demand.md)

## Proof depends on

- [n-firm Cournot game with general demand](cournot-game-general-demand.md)

## Sources

- [Novshek (1980), Cournot Equilibrium with Free Entry, Review of Economic Studies 47](https://doi.org/10.2307/2297299)
