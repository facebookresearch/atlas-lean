# Nonatomic strategic game

A nonatomic strategic game models a continuum of individually negligible players: each player's payoff depends on its own action and on the distribution of actions across the population, so no single deviation changes that distribution.

**Setting.** Let $(T,\mathcal{T},\mu)$ be an atomless probability space of players and let $A$ be a nonempty compact metric space of actions. Let $\mathcal{M}(A)$ be the set of Borel probability measures on $A$ with the topology of weak convergence, a compact metrizable space, and let $C(A\times\mathcal{M}(A))$ be the Banach space of real continuous functions on $A\times\mathcal{M}(A)$ with the supremum norm and its Borel $\sigma$-algebra.

**Definition (Nonatomic strategic game).** A nonatomic strategic game is a measurable map $u:T\to C(A\times\mathcal{M}(A))$, written $t\mapsto u_t$; the number $u_t(a,\nu)$ is the payoff of player $t$ from action $a$ when the population action distribution is $\nu$. A pure strategy profile is a measurable map $f:T\to A$, and its action distribution is the image measure $\mu\circ f^{-1}\in\mathcal{M}(A)$. The profile $f$ is a pure-strategy Nash equilibrium if for $\mu$-almost every $t\in T$

$$
u_t\bigl(f(t),\mu\circ f^{-1}\bigr)\ge u_t\bigl(a,\mu\circ f^{-1}\bigr)\quad\text{for all }a\in A.
$$

Because $\mu$ is atomless, changing $f$ on one player, or on any $\mu$-null set, leaves $\mu\circ f^{-1}$ unchanged, so unilateral deviations do not move the distribution. When $A$ is finite, $\mathcal{M}(A)$ is the simplex $\Delta(A)$ and continuity in the action argument is automatic. Games in which payoffs depend on the distribution only through its mean, for $A\subset\mathbb{R}^n$, are a special case.

## Depends on

None.

## Proof depends on

None.

## Sources

- [Schmeidler, D. (1973). Equilibrium points of nonatomic games. Journal of Statistical Physics 7, 295-300](https://doi.org/10.1007/bf01014905)
