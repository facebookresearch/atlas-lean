# Virtual Nash implementation of every SCF

Abreu and Sen showed that once lotteries are allowed and approximate implementation suffices, Maskin monotonicity disappears as a constraint: with three or more agents and preferences over lotteries that change with the state, every social choice function is virtually implementable in Nash equilibrium.

**Setting.** Use the framework of [virtual implementation](virtual-implementation.md) under complete information with $n\ge 3$ agents, a finite outcome set $A$ and a finite set of states $\Theta$. Agent $i$ evaluates lotteries $p\in\Delta(A)$ by $u_i(p,\theta)=\sum_{a}p(a)u_i(a,\theta)$. Assume that for all states $\theta\ne\phi$ there are an agent $i$ and lotteries $p,p'$ with

$$
u_i(p,\theta)>u_i(p',\theta)\qquad\text{and}\qquad u_i(p',\phi)>u_i(p,\phi).
$$

**Theorem (Abreu and Sen 1991, strict-ranking case).** Suppose also that every agent strictly ranks the pure alternatives and that no pure alternative is ranked first by all agents at any state. Then every social choice function $f:\Theta\to\Delta(A)$ is virtually implementable in pure-strategy Nash equilibrium: for every $\varepsilon>0$ there are $f_\varepsilon$ with $\max_\theta d(f(\theta),f_\varepsilon(\theta))\le\varepsilon$ and a mechanism whose Nash equilibrium outcomes at each $\theta$ are exactly $\{f_\varepsilon(\theta)\}$.

## Depends on

- [Virtual implementation](virtual-implementation.md)

## Proof depends on

None.

## Expansion

- Perturb $f$ to $f_\varepsilon(\theta)=(1-\varepsilon)f(\theta)+\varepsilon\,p_\theta$, where the small lotteries $p_\theta$ are chosen so that each value $f_\varepsilon(\theta)$ lies in the interior of $\Delta(A)$ and the reversals between distinct states occur in a neighborhood of $f_\varepsilon(\theta)$.
- Interior values are never maximal over $\Delta(A)$ for an agent who is not indifferent among all outcomes, so no veto power holds vacuously for $f_\varepsilon$.
- The reversal lotteries, shrunk toward $f_\varepsilon(\theta)$, show that $f_\varepsilon$ is Maskin monotone over $\Delta(A)$.
- Maskin's theorem for $n\ge 3$ then yields a mechanism that Nash-implements $f_\varepsilon$, which lies within $\varepsilon$ of $f$.

## Sources

- [Abreu and Sen, Virtual Implementation in Nash Equilibrium, Econometrica 59 (1991)](https://doi.org/10.2307/2938171)
