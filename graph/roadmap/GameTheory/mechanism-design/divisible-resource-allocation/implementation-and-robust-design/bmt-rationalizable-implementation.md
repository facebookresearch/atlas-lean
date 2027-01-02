# Rationalizable implementation needs strict Maskin monotonicity

Bergemann, Morris and Tercieux studied implementation in rationalizable strategies under complete information: a strict form of Maskin monotonicity is necessary, and for responsive social choice functions it is also sufficient under a mild no-worst-alternative condition, with no economic assumption.

**Setting.** There are $n\ge 2$ agents, a finite outcome set $A$, lotteries $\Delta(A)$ and a finite set of states $\Theta$ commonly known to the agents; agent $i$ has von Neumann-Morgenstern utility $u_i(\cdot,\theta)$. A social choice function is $f:\Theta\to A$. A mechanism $(M,g)$ with $g:M\to\Delta(A)$ rationalizably implements $f$ if at every $\theta$ the set of rationalizable message profiles is nonempty and each of them yields $f(\theta)$.

- **Strict Maskin monotonicity.** For all $\theta,\theta'$: if for every $i$ and every $y\in\Delta(A)$, $u_i(f(\theta),\theta)>u_i(y,\theta)$ implies $u_i(f(\theta),\theta')\ge u_i(y,\theta')$, then $f(\theta')=f(\theta)$. (With a strict inequality at $\theta'$ too, (b) below would fail. Let all agents rank $a$ over $b$ over $c$ at $\theta$, let $a$ and $b$ tie above $c$ at $\theta'$, and let $f(\theta)=a$, $f(\theta')=b$. Messages that are rationalizable at $\theta$ remain so at $\theta'$, where they yield $a$.)
- **Responsiveness.** $\theta\ne\theta'$ implies $f(\theta)\ne f(\theta')$.
- **No worst alternative.** For every $i$ and $\theta$ there is $y\in\Delta(A)$ with $u_i(f(\theta'),\theta)>u_i(y,\theta)$ for all $\theta'\in\Theta$.

**Theorem (Bergemann, Morris and Tercieux 2011).** (a) Every rationalizably implementable social choice function satisfies strict Maskin monotonicity. (b) If $n\ge 3$ and $f$ is responsive and satisfies strict Maskin monotonicity and no worst alternative, then $f$ is rationalizably implementable.

## Depends on

None.

## Proof depends on

None.

## Expansion

- Necessity: if the antecedent of strict monotonicity holds but $f(\theta')\ne f(\theta)$, the messages rationalizable at $\theta$ remain best responses at $\theta'$ to the same conjectures over rationalizable messages. A deviation that ties with $f(\theta)$ at $\theta$ against such a conjecture is itself a best response, hence rationalizable, hence also yields $f(\theta)$; every other deviation is strictly worse at $\theta$ and so is no better at $\theta'$. The antecedent alone would not exclude ties that become profitable. Hence the messages stay rationalizable and yield $f(\theta)$ at $\theta'$.
- Sufficiency: agents report states and lottery-valued tests; responsiveness lets the designer read the reported state off the targeted outcome, and strict reversals supplied by strict monotonicity punish rationalizable misreports.
- No worst alternative provides lotteries strictly worse than every outcome of $f$, used to make inconsistent reports never best responses, so iterated deletion leaves only profiles that yield $f(\theta)$.

## Sources

- [Bergemann, Morris and Tercieux, Rationalizable implementation, Journal of Economic Theory 146 (2011), 1253-1274](https://doi.org/10.1016/j.jet.2010.12.011)
