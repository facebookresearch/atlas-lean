# Continuous implementation requires Maskin monotonicity

Oury and Tercieux asked which social choice functions can be partially implemented not only at complete information but at every nearby model of beliefs: such continuous implementation forces Maskin monotonicity, and with small transfers a strict version of monotonicity suffices.

**Setting.** There are $n\ge 2$ agents, a finite set of states $\Theta$, a finite outcome set $A$ with lotteries $\Delta(A)$ and von Neumann-Morgenstern utilities $u_i(\cdot,\theta)$; $f:\Theta\to A$ is a social choice function. Complete information at $\theta$ corresponds to the profile of belief hierarchies in which $\theta$ is common knowledge. A mechanism continuously implements $f$ if for every $\theta$, every sequence of type profiles (in the universal type space with the product topology) converging to the complete-information profile at $\theta$ admits interim equilibria whose outcome distributions converge to $f(\theta)$.

- **Maskin monotonicity.** If $\{y:u_i(f(\theta),\theta)\ge u_i(y,\theta)\}\subseteq\{y:u_i(f(\theta),\theta')\ge u_i(y,\theta')\}$ for every $i$, then $f(\theta')=f(\theta)$.
- **Strict Maskin monotonicity.** The same conclusion whenever, for every $i$, each lottery strictly worse than $f(\theta)$ at $\theta$ is strictly worse than $f(\theta)$ at $\theta'$.

**Theorem (Oury and Tercieux 2012).** (a) If a mechanism continuously implements $f$, then $f$ satisfies Maskin monotonicity. (b) Suppose $n\ge 3$, the designer may use transfers bounded by any prescribed $\delta>0$ that vanish on the equilibrium path, and $f$ is responsive and satisfies strict Maskin monotonicity and no worst alternative; then $f$ is continuously implementable.

## Depends on

None.

## Proof depends on

None.

## Expansion

- Necessity: rationalizable outcomes are upper hemicontinuous in belief hierarchies, and Weinstein–Yildiz-type constructions show that any rationalizable action at the complete-information profile is the unique rationalizable action at some nearby type.
- Continuity of partial implementation along all nearby types therefore forces every rationalizable message at complete information to yield $f(\theta)$, that is, full implementation in rationalizable strategies at complete information.
- Rationalizable implementation implies the monotonicity condition, which gives (a); for (b), a rationalizably implementing mechanism with small transfers exists under the stated conditions, and rationalizable implementation is preserved on a neighborhood of complete information.

## Sources

- [Oury and Tercieux, Continuous Implementation, Econometrica 80 (2012), 1605-1637](https://doi.org/10.3982/ecta8577)
