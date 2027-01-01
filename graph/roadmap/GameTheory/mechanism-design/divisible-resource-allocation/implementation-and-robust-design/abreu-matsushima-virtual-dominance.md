# Virtual implementation in iterated strict dominance

Abreu and Matsushima strengthened virtual implementation from Nash equilibrium to the far more demanding iterated deletion of strictly dominated strategies: with three or more agents, every social choice function is virtually implementable by a finite mechanism that uses only arbitrarily small fines.

**Setting.** Use the framework of [virtual implementation](virtual-implementation.md) under complete information with $n\ge 3$ agents, a finite outcome set $A$ and a finite set of states $\Theta$. A mechanism assigns to each message profile a lottery in $\Delta(A)$ and a fine $c_i\ge 0$ for each agent, who receives payoff $u_i(p,\theta)-c_i$. Assume that for all $\theta\ne\phi$ some agent $i$ and lotteries $p,p'$ satisfy

$$
u_i(p,\theta)>u_i(p',\theta)\qquad\text{and}\qquad u_i(p',\phi)>u_i(p,\phi).
$$

**Theorem (Abreu and Matsushima 1992).** Under these assumptions, for every social choice function $f:\Theta\to\Delta(A)$, every $\varepsilon>0$ and every $\delta>0$ there is a finite mechanism with all fines in $[0,\delta]$ such that at each state $\theta$ iterated deletion of strictly dominated messages leaves a unique message profile, whose lottery $f_\varepsilon(\theta)$ satisfies $d(f(\theta),f_\varepsilon(\theta))\le\varepsilon$ and at which no fine is paid.

## Depends on

- [Virtual implementation](virtual-implementation.md)

## Proof depends on

None.

## Expansion

- First elicit preference classes, here under the additional assumption that no agent is indifferent among all outcomes at any state. With small probability the outcome is a lottery chosen by one agent's first report, by the elicitation construction of the source; under that assumption it is strictly dominant for each agent to reveal which class of states with the same preferences of hers contains the true state. The reversal assumption separates two states through some agent only, so an agent whose preferences are the same at both cannot be made to reveal more; the classes reported by all agents together determine the state. If an agent is indifferent among all outcomes at some state, no lottery makes her prefer one report strictly there; the assumptions of the theorem allow this, and the case needs a further test with transfers that is still to be written.
- Each agent also sends $K$ reports of the whole state. The remaining probability is split into $K$ slices, slice $k$ assigning $f$ at the state that at least $n-1$ agents name in their $k$-th reports, and a fixed outcome if there is none. An agent who is among the first to name a state other than the one determined by the first reports pays a fine, and every such report costs a further, much smaller fine; all fines are small relative to the probability of the first-report lottery.
- Iterated deletion proceeds slice by slice: once earlier reports are pinned to the truth, consider an untruthful report in slice $k$. If all others are truthful there, changing it to the truth leaves the outcome of the slice unchanged and saves the smaller fine. If some other agent is untruthful there too, changing it saves the fine for first deviators and changes the outcome by at most order $1/K$. Choosing $K$ large relative to $1/\delta$ therefore makes every untruthful report strictly dominated.
- The surviving profile reports the truth everywhere, pays no fines, and yields a lottery within $\varepsilon$ of $f(\theta)$.

## Sources

- Dilip Abreu and Hitoshi Matsushima, "Virtual Implementation in Iteratively Undominated Strategies: Complete Information", *Econometrica* 60(5):993–1008, 1992, [doi:10.2307/2951536](https://doi.org/10.2307/2951536).
