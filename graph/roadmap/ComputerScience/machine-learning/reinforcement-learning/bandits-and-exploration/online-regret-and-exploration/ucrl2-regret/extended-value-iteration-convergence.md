# Convergence and stopping guarantee for extended value iteration

Let $\mathcal S$ and $\mathcal A$ be nonempty finite sets of states and actions. For each $(s,a)$ fix a probability law $\hat p(\cdot\mid s,a)$ on $\mathcal S$, a number $\hat r(s,a)\in[0,1]$ and real radii $d(s,a)>0$ and $d'(s,a)\ge 0$. Let $\mathcal M$ consist of all MDPs on these sets whose transition laws $q$ and mean rewards $r$ satisfy, at every pair,

$$
\lVert q(\cdot\mid s,a)-\hat p(\cdot\mid s,a)\rVert_1\le d(s,a),
\qquad |r(s,a)-\hat r(s,a)|\le d'(s,a).
$$

Suppose at least one member is communicating: for each pair of distinct states some stationary deterministic policy reaches the second from the first in finite expected time. For a single state this condition is vacuous by convention here. A single action is allowed.

In the combined MDP $M^+$, an action at $s$ consists of $a\in\mathcal A$ and an admissible law and mean for $(s,a)$. Write $\mathcal P(s,a)$ for the allowed laws and $r^+(s,a)=\hat r(s,a)+d'(s,a)$ for the upper endpoint in (5) of the source. Starting from $u_0=0$, extended value iteration computes

$$
u_{i+1}(s)=\max_{a\in\mathcal A}\left(r^+(s,a)+
\max_{q\in\mathcal P(s,a)}\sum_{x\in\mathcal S}q(x)u_i(x)\right).
$$

For the inner maximum, Figure 2 uses one ordering of the states by nonincreasing $u_i$ throughout iteration $i$, including a common choice of order for ties. If $x_1$ is first, the rule starts at $\hat p(\cdot\mid s,a)$ and transfers $\min\{d(s,a)/2,1-\hat p(x_1\mid s,a)\}$ to $x_1$, taking mass from the last states first.

Write $\rho(M^+,\pi,s)$ for the limit of expected total reward divided by the number of steps under a stationary deterministic policy $\pi$ from $s$. Let $\rho^\star=\max_\pi\rho(M^+,\pi,s)$ be the optimal average reward of $M^+$, common to all initial states. The increments $b_i(s)=u_{i+1}(s)-u_i(s)$ converge to $\rho^\star$ for every $s$. For every $\varepsilon>0$, the iteration stops in finite time under the test

$$
\max_s b_i(s)-\min_s b_i(s)<\varepsilon.
$$

At that iteration the greedy policy $\pi_i$ selecting the maximizing extended actions for $u_i$ satisfies $\rho(M^+,\pi_i,s)\ge\rho^\star-\varepsilon$ for every initial state $s$.

## Depends on

- [Markov decision process](../../../../../heuristic-search-and-planning/value-iteration/mdp.md)
- [Diameter of a Markov decision process](../diameter-of-an-mdp.md)
- [Regret against the optimal average reward](../regret-against-optimal-average-reward.md)
- [UCRL2 and extended value iteration](../ucrl2-and-extended-value-iteration.md)

## Proof depends on

- [Maximizing a linear function over an $\ell_1$ ball of probability laws](maximizing-a-linear-function-over-an-l1-ball-of-laws.md), for the inner maximum and the attainment of the maxima in $M^+$
- [Average reward bounds from one step of value iteration](span-bounds-for-one-step-of-value-iteration.md), for the guarantee of the greedy policy at the stopping iteration

## Expansion

The inner maximum and the guarantee of the greedy policy once the test holds have pages, listed above. What is left is the convergence of the increments $b_i(s)$ to $\rho^\star$, which gives the finite stopping time and that $\rho^\star$ does not depend on the initial state. Appendix B needs the convergence argument for finite action sets with the maximization restricted to policies with aperiodic transition matrices. Specifically, (42) restricts the eventual maximum over these policies to those preserving the optimal average reward vector under their transition matrix. The remaining step is the passage from this restriction to the increment limit (43), which gives the convergence and the finite stopping time; the guarantee of the greedy policy at a successful test is proved from the page on one step of value iteration. The appendix adapts the argument of M. L. Puterman, *Markov Decision Processes* (1994), Lemma 9.4.3, Theorems 9.4.4 and 9.4.5(a), Corollary 9.4.6 and Theorem 8.5.6 (not read; unverified).

## Sources

- T. Jaksch, R. Ortner and P. Auer, [Near-optimal Regret Bounds for Reinforcement Learning](https://www.jmlr.org/papers/volume11/jaksch10a/jaksch10a.pdf), *Journal of Machine Learning Research* 11 (2010), 1563–1600: Section 1, p. 1564 (average reward and Definition 1), Sections 3.1.1–3.1.3, pp. 1569–1572 ((1), (2), (5), Figure 2 and Theorem 7), Appendix B, p. 1591 ((42) and (43)).
