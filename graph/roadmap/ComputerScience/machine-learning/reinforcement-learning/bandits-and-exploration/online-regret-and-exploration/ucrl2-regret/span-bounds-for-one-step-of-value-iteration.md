# Average reward bounds from one step of value iteration

Let $S$ be a finite nonempty set of states. For each $s\in S$ let $E(s)$ be a nonempty set of actions, possibly infinite, and let each $e\in E(s)$ have a reward $r(s,e)\in\mathbb R$ and a probability law $q_{s,e}$ on $S$. A stationary deterministic policy $\pi$ chooses $\pi(s)\in E(s)$ for every $s$; write $r_\pi(s)=r(s,\pi(s))$ and $P_\pi(s,x)=q_{s,\pi(s)}(x)$. For $T\ge1$ let

$$
\rho_T(\pi,s)=\frac1T\sum_{t=0}^{T-1}(P_\pi^tr_\pi)(s),
$$

the expected average reward over the first $T$ steps of the chain with transition matrix $P_\pi$ started at $s$.

Let $u:S\to\mathbb R$, suppose that for every $s$ the maximum

$$
(\mathcal Tu)(s)=\max_{e\in E(s)}\Bigl(r(s,e)+\sum_xq_{s,e}(x)u(x)\Bigr)
$$

is attained, and let $b=\mathcal Tu-u$. Then:

1. $\limsup_{T\to\infty}\rho_T(\pi,s)\le\max_xb(x)$ for every policy $\pi$ and every $s$.
2. If $\pi$ attains the maximum at every state, then $\liminf_{T\to\infty}\rho_T(\pi,s)\ge\min_xb(x)$ for every $s$.

More precisely, for every $T\ge1$ the two bounds hold for $\rho_T$ up to the error $2\max_x|u(x)|/T$.

## Depends on

- [Markov decision process](../../../../../heuristic-search-and-planning/value-iteration/mdp.md)

## Proof depends on

- Products and powers of stochastic matrices are stochastic matrices, so they have nonnegative entries and map the constant function $1$ to itself: Mathlib's `Matrix.rowStochastic` is a submonoid of the square matrices, closed under products and powers (`Submonoid.mul_mem`, `Submonoid.pow_mem`)

## Related results

- [Average-reward optimality equation](../../../../../heuristic-search-and-planning/markov-decision-processes/average-reward-optimality-equation.md), the case $b$ constant
- [Average-reward optimality from a Bellman solution](../../../markov-decision-processes/average-reward-verification.md), for finitely many actions: when the increment $b$ is a constant $\rho$, the pair $(\rho,u)$ solves the Bellman equation there, and items 1 and 2 give its bounds on the upper gain and on the means of the greedy policy

## Expansion

Compare the bounds with the stopping rule of relative value iteration in a textbook on Markov decision processes and give the place.

## Sources

- M. L. Puterman, *Markov Decision Processes: Discrete Stochastic Dynamic Programming*, Wiley, 1994, Chapter 8 (not read; unverified): background, for value iteration with the average reward criterion.
- The statement in this form and its proof are derived here.
