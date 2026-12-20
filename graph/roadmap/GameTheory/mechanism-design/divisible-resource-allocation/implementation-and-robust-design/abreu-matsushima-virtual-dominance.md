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

- Each agent sends $K+1$ reports of the state; with small probability the outcome is a reversal lottery chosen by agent-specific dictatorship on the first report, which makes truthful first reports strictly dominant.
- The remaining probability is split into $K$ slices, slice $k$ assigning $f$ evaluated at the $k$-th reports; a small fine is levied on the first agent whose $k$-th report departs from the consensus of earlier reports.
- Iterated deletion proceeds slice by slice: once earlier reports are pinned to the truth, deviating in slice $k$ gains at most order $1/K$ but costs a fixed fine, so choosing $K$ large relative to $1/\delta$ makes every untruthful report strictly dominated.
- The surviving profile reports the truth everywhere, pays no fines, and yields a lottery within $\varepsilon$ of $f(\theta)$.

## Sources

- Dilip Abreu and Hitoshi Matsushima, "Virtual Implementation in Iteratively Undominated Strategies: Complete Information", *Econometrica* 60(5):993–1008, 1992, [doi:10.2307/2951536](https://doi.org/10.2307/2951536).
