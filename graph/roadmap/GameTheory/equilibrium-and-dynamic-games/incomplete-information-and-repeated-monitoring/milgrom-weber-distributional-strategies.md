# Milgrom–Weber distributional strategies Bayesian equilibrium theorem

Milgrom and Weber (1985) proposed to represent a player's behavior in a game with incomplete information by a distributional strategy, a joint distribution of the player's type and action whose type marginal is the prior. The space of distributional strategies is compact in the topology of weak convergence, and under two mild conditions, equicontinuous payoffs and absolutely continuous information, payoffs are continuous on it. This gives a general existence theorem for Bayesian equilibria and, with finitely many actions, finitely many states, and atomless types that are conditionally independent given the state, an existence theorem in pure strategies.

## Statement

Consider a Bayesian game with prior $\eta$ on $T=T_0\times T_1\times\cdots\times T_n$, compact metric action sets $A_i$ and bounded measurable payoffs $u_i\colon A\times T\to\mathbb{R}$, and the following conditions.

- **Equicontinuous payoffs.** For every player $i$ the family of functions $\lbrace u_i(\cdot,t) : t\in T\rbrace$ on $A$ is equicontinuous.
- **Absolutely continuous information.** The prior $\eta$ is absolutely continuous with respect to the product $\eta_0\otimes\eta_1\otimes\cdots\otimes\eta_n$ of its marginals.

1. **Existence.** If both conditions hold, the game has an equilibrium in distributional strategies.
2. **Pure strategies.** Suppose in addition that $T_0$ is finite, every $A_i$ is finite, every marginal $\eta_i$ with $i\ge 1$ is atomless, the types $t_1,\dots,t_n$ are conditionally independent given $t_0$, and each $u_i$ depends on $t$ only through $(t_0,t_i)$. Then the game has an equilibrium in pure strategies $\alpha_i\colon T_i\to A_i$.

## Depends on

- [Bayesian type spaces and public monitoring](bayesian-type-spaces-and-public-monitoring.md)
- [Debreu–Glicksberg–Fan continuous game equilibrium existence theorem](../continuous-discontinuous-and-supermodular-games/debreu-glicksberg-fan-existence.md)

## Proof depends on

- [Debreu–Glicksberg–Fan continuous game equilibrium existence theorem](../continuous-discontinuous-and-supermodular-games/debreu-glicksberg-fan-existence.md)
- [Bayesian type spaces and public monitoring](bayesian-type-spaces-and-public-monitoring.md)

## Expansion

- Show that the set of distributional strategies of player $i$ is a nonempty convex subset of the probability measures on $T_i\times A_i$ that is compact in the topology of weak convergence, using tightness of $\eta_i$ and compactness of $A_i$.
- Show that $U_i$ is continuous on the product of these sets under the two conditions: rewrite $U_i$ as an integral against the product of the distributional strategies with the density of $\eta$ with respect to the product of marginals, and approximate that density by continuous functions.
- $U_i$ is linear in $\mu_i$; apply the pure strategy existence statement for continuous quasiconcave games on compact convex subsets of locally convex spaces.
- Pure strategies: with finitely many actions, finitely many states $t_0$ and atomless conditionally independent types, use the Dvoretzky–Wald–Wolfowitz theorem to replace each player's randomization by a measurable partition of that player's types that induces the same conditional action distributions given $t_0$, so that every other player's payoffs are unchanged.

## Sources

- Paul R. Milgrom and Robert J. Weber, "Distributional Strategies for Games with Incomplete Information", *Mathematics of Operations Research* 10(4):619–632, 1985, [doi:10.1287/moor.10.4.619](https://doi.org/10.1287/moor.10.4.619).
