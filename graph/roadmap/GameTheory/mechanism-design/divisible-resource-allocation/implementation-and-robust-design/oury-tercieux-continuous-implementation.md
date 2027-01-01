# Continuous implementation requires Maskin monotonicity

Oury and Tercieux asked which social choice functions can be partially implemented not only at complete information but at every nearby model of beliefs: if messages may carry small costs, such continuous implementation forces Maskin monotonicity, and with small transfers a strict version of monotonicity suffices for responsive functions.

**Setting.** There are $n\ge 2$ agents, a finite set of states $\Theta$, a finite outcome set $A$ with lotteries $\Delta(A)$ and von Neumann-Morgenstern utilities $u_i(\cdot,\theta)$; $f:\Theta\to A$ is a social choice function. A mechanism has countable message sets $M_i$ and an outcome function $g:\prod_iM_i\to\Delta(A)$.

**Costs of messages.** The state of nature has a second coordinate. It either makes all messages free, or, for one agent $i$ and one $m_i\in M_i$, it makes $m_i$ free and lets every other message cost agent $i$ a fixed small amount $\eta>0$. Complete information at $\theta$ corresponds to the profile of types for which it is common knowledge that the first coordinate is $\theta$ and that all messages are free.

**Definition (Continuous implementation).** A mechanism continuously implements $f$ if on every countable type space over these states that contains all complete-information types there is an equilibrium, pure at these types, with the following property. For every $\theta$ its outcome converges to $f(\theta)$ along every sequence of type profiles whose belief hierarchies converge, in the product topology, to the complete-information profile at $\theta$. So one equilibrium has to serve all $\theta$ and all sequences, and at complete information it yields $f(\theta)$.

- **Maskin monotonicity.** If $\{y\in\Delta(A):u_i(f(\theta),\theta)\ge u_i(y,\theta)\}\subseteq\{y\in\Delta(A):u_i(f(\theta),\theta')\ge u_i(y,\theta')\}$ for every $i$, then $f(\theta')=f(\theta)$.
- **Strict Maskin monotonicity.** The same conclusion whenever, for every $i$, each lottery strictly worse than $f(\theta)$ at $\theta$ is at most as good as $f(\theta)$ at $\theta'$.

**Theorem (Oury and Tercieux 2012).** (a) If a mechanism continuously implements $f$, then $f$ satisfies Maskin monotonicity. (b) Suppose $n\ge 3$, the designer may use lotteries and transfers bounded by any prescribed $\delta>0$, and $f$ is responsive and satisfies strict Maskin monotonicity and no worst alternative (see [rationalizable implementation](bmt-rationalizable-implementation.md)); then a finite mechanism, with no transfers at its rationalizable profiles under complete information, continuously implements $f$. Here the mechanism is due to Chen, Kunimoto, Sun and Xiong (2021).

**Remark.** Without the costs of messages (a) fails. Let there be two states, let every agent be indifferent among all outcomes at both, and let $f$ take two values. Let agent $1$ name a state, and let her name the one she thinks more likely, with a fixed rule for ties; the outcome is the value of $f$ there. This is an equilibrium on every type space, and it yields $f(\theta)$ near complete information at $\theta$. But $f$ is not Maskin monotone.

## Depends on

- [Rationalizable implementation needs strict Maskin monotonicity](bmt-rationalizable-implementation.md)

## Proof depends on

None.

## Expansion

- Necessity: take one countable type space that contains the complete-information types and, for every message profile $m$ and every ordered pair of states $\theta,\theta'$, the types constructed in the next step, and fix the equilibrium on it. Let $m$ be its message profile at the complete-information types for $\theta$, so $g(m)=f(\theta)$, and let the lower contour sets of $f(\theta)$ at $\theta$ be contained in those at $\theta'$. No agent gains at $\theta$ by leaving $m$, hence none gains at $\theta'$.
- Construct types near complete information at $\theta'$. A type of level $1$ of agent $i$ is sure of $\theta'$, of the state in which only $m_i$ is free, and of the others' complete-information types for $\theta$. A type of level $k\ge2$ is sure of $\theta'$ and of the others' types of level $k-1$; she gives probability $1-\frac1k$ to all messages being free and $\frac1k$ to only $m_i$ being free. By induction on $k$ the only best response of these types is $m_i$. As $k\to\infty$ they converge to complete information at $\theta'$, so $f(\theta)=f(\theta')$.
- In the same way every message that is rationalizable at complete information, once the message sets are suitably reduced, is the only best response of some nearby type. So $f$ is even implemented in rationalizable strategies by a part of the mechanism.
- For (b), a finite mechanism with small transfers implements $f$ in rationalizable strategies under the stated conditions. Rationalizable messages are upper hemicontinuous in the belief hierarchies, so near complete information at $\theta$ only messages that yield $f(\theta)$ remain.

## Sources

- [Oury and Tercieux, Continuous Implementation, Econometrica 80 (2012), 1605-1637](https://doi.org/10.3982/ecta8577)
- [The working paper of the same title](https://d.repec.org/n?u=RePEc:ads:wpaper:0090&r=), Section 2, Definitions 4 and 5, Theorems 1 to 3
- [Chen, Kunimoto, Sun and Xiong, Rationalizable implementation in finite mechanisms, Games and Economic Behavior 129 (2021), 181-197](https://www.sciencedirect.com/science/article/abs/pii/S0899825621000762)
