# Size, diameter and optimal average reward of the lower-bound MDPs

Let $M$ be the [composite MDP and $M'$ the merged two-state MDP](lower-bound-mdps-for-a-given-diameter.md) built from $k$ copies of the two-state MDP with $A'$ actions and parameters $\delta$ and $\varepsilon$.

1. $M$ has $2k$ states and $2A' + 1$ actions; with $k = \lfloor S/2 \rfloor$ and $A' = \lfloor (A - 1)/2 \rfloor$ these are at most $S$ and at most $A$.
2. The two-state MDP has [diameter](../diameter-of-an-mdp.md) $1/\delta$.
3. For $A' \ge 2$, the composite MDP $M$ has diameter at most $2(1/\delta + \lceil \log_{A'} k \rceil)$, twice the time it takes to travel to or from the root of the tree from any state. For natural numbers $S, A \ge 10$ and $D \ge 12$ with $D \ge 20 \log_A S$, and $\delta = 4/D$, $k = \lfloor S/2 \rfloor$ and $A' = \lfloor (A - 1)/2 \rfloor$, this is at most $D$.
4. The [optimal average reward](../regret-against-optimal-average-reward.md) of $M'$ is $\dfrac{\delta + \varepsilon}{2\delta + \varepsilon}$, and $M$ has the same optimal average reward.

## Depends on

- [Two-state and composite MDPs for the diameter lower bound](lower-bound-mdps-for-a-given-diameter.md)
- [Diameter of a Markov decision process](../diameter-of-an-mdp.md)
- [Regret against the optimal average reward](../regret-against-optimal-average-reward.md)

## Proof depends on

None.

## Sources

- T. Jaksch, R. Ortner and P. Auer, "Near-optimal Regret Bounds for Reinforcement Learning", *Journal of Machine Learning Research* 11 (2010), 1563–1600, [PDF](https://www.jmlr.org/papers/volume11/jaksch10a/jaksch10a.pdf): Section 6, p. 1582 ("The diameter of this MDP is $D' = 1/\delta = D/4$"), p. 1583 ("The diameter of the resulting MDP is at most $2(D/4 + \lceil \log_{A'} k \rceil)$, which is twice the time it takes to travel to or from the root for any state in the MDP. Thus we have constructed an MDP $M$ with $\le S$ states, $\le A$ actions, and diameter $\le D$", and, of the merged MDP, "its optimal average reward is the same"), and p. 1585 ("Calculating the stationary distribution, we find that the optimal average reward for the MDP $M'$ is $\frac{\delta+\varepsilon}{2\delta+\varepsilon}$"). The construction there uses $\delta = 4/D \le \frac13$, that is $D \ge 12$ (p. 1582). The source does not spell out why the bound in item 3 is at most $D$; checked here: it needs $\lceil \log_{A'} k \rceil \le D/4$, and for $A \ge 10$ (so $A' \ge 4$), $\log_{A'} k \le \log_{A'} S \le 1.67 \log_A S \le 0.084\,D$ by $D \ge 20 \log_A S$, while $0.084\,D + 1 \le D/4$ for $D \ge 7$.
