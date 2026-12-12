# Exact implementation with small fines

Abreu and Matsushima showed that, with three or more agents and preferences separable in a decision and money, every social choice function can be implemented exactly, not just approximately, in iteratively weakly undominated strategies by a finite mechanism whose fines are arbitrarily small and never paid on the solution path.

**Setting.** There are $n\ge 3$ agents, a finite set $D$ of decisions and a finite set of states $\Theta$ commonly known to the agents. Decisions may be randomized over time: an outcome specifies a measurable path assigning a decision to each instant of $[0,1]$ together with fines $c_i\ge 0$, and agent $i$'s payoff is

$$
\int_0^1 u_i(d(s),\theta)\,ds-c_i .
$$

Assume no agent is indifferent among all decisions at any state, and that for all $\theta\ne\phi$ there are an agent $i$ and decisions $d,d'$ with $u_i(d,\theta)>u_i(d',\theta)$ and $u_i(d',\phi)>u_i(d,\phi)$.

**Theorem (Abreu and Matsushima 1994).** Under these assumptions, for every social choice function $f:\Theta\to D$ and every $\delta>0$ there is a finite mechanism with all fines in $[0,\delta]$ such that, at each state $\theta$, iterated deletion of weakly dominated messages leaves message profiles that all yield the decision $f(\theta)$ at every instant and no fines.

## Depends on

None.

## Proof depends on

None.

## Expansion

- Split $[0,1]$ into $K$ intervals; each agent reports the state once per interval plus an initial report, and small fines tied to the reversal pairs make an untruthful initial report weakly dominated without altering the decision path.
- In each interval the decision is $f$ at the reported state, and a fine of size at most $\delta$ falls on the first agent to deviate from the earlier consensus.
- For $K$ large, changing one interval's report shifts payoff by at most order $1/K$, which the fine outweighs, so deviations are weakly dominated round by round.
- Because time-sharing replaces lotteries and fines replace the reversal lotteries used for virtual implementation, the surviving profiles produce $f(\theta)$ at every instant and pay no fines.

## Sources

- [Abreu and Matsushima, Exact Implementation, Journal of Economic Theory 64 (1994), 1-19](https://doi.org/10.1006/jeth.1994.1051)
