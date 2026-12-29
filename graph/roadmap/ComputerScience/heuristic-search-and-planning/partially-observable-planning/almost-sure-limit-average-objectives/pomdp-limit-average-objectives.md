# Almost-sure winning for limit-average objectives in POMDPs

Here a POMDP $G = (S, A, \delta, O, \gamma, s_0)$ is a [finite POMDP](../finite-pomdps.md) whose observation is a function of the current state. Its states form a finite set $S$ and its actions a finite set $A$; for each $s \in S$ and $a \in A$, $\delta(s, a)$ is a probability distribution on $S$ giving the probability $\delta(s, a)(s')$ of moving to $s'$; its observations form a finite set $O$, and $\gamma : S \to O$ is its observation function; and $s_0$ is its initial state. A play is an infinite sequence $\rho = s_0 a_0 s_1 a_1 \dots$ of states and actions with $\delta(s_i, a_i)(s_{i+1}) > 0$ for every $i$.

A strategy $\sigma$ assigns to every finite prefix $w = s_0 a_0 \dots s_n$ of a play a probability distribution $\sigma(w)$ on $A$, and it must be observation-based: prefixes with the same sequence $\gamma(s_0) a_0 \gamma(s_1) \dots \gamma(s_n)$ of observations and actions get the same distribution. The strategy determines a probability measure $\mathbb{P}^\sigma$ on the Borel sets of plays, under which the set of plays extending $s_0$ has probability $1$ and the set of plays extending $w a s$ has the probability of the set of plays extending $w$ multiplied by $\sigma(w)(a)\, \delta(s_n, a)(s)$. Equivalently, a strategy can be given with memory: a countable set $M$ of memory states, an initial memory state $m_0 \in M$, a function assigning to each memory state a probability distribution on $A$ from which the next action is drawn, and a function assigning to each memory state, observation and action a probability distribution on $M$ from which the memory state is updated after the action has been played and the observation of the new state received. The strategy is finite-memory if it can be given with a finite set $M$, and pure if both functions take only point masses.

For a reward function $r : S \times A \to [0, 1]$, the limit-average reward of a play $\rho = s_0 a_0 s_1 a_1 \dots$ is

$$
\mathrm{LimAvg}(\rho) = \liminf_{n \to \infty} \frac{1}{n} \sum_{i=0}^{n} r(s_i, a_i).
$$

The qualitative objective is $\mathrm{LimAvg}_{=1} = \{\rho : \mathrm{LimAvg}(\rho) = 1\}$, and for a threshold $\lambda \in (0, 1)$ the quantitative objective is $\mathrm{LimAvg}_{>\lambda} = \{\rho : \mathrm{LimAvg}(\rho) > \lambda\}$. A strategy $\sigma$ is almost-sure winning for an objective $\varphi$ if $\mathbb{P}^\sigma(\varphi) = 1$. When POMDPs and reward functions are inputs to algorithms, their transition probabilities and rewards are rational numbers.

## Depends on

- [Finite POMDPs](../finite-pomdps.md)

## Proof depends on

None.

## Sources

- K. Chatterjee and M. Chmelík, *POMDPs under probabilistic semantics*, Artificial Intelligence 221 (2015), 46–72, doi:[10.1016/j.artint.2014.12.009](https://doi.org/10.1016/j.artint.2014.12.009) (not read; unverified); read in arXiv:1308.4846v1: §2, Definition 1, p. 4, and Remark 1, p. 4, where the source also assumes, for convenience, that no state other than $s_0$ has the observation $\gamma(s_0)$, a convention this page does not impose; plays and observation-based strategies, pp. 4–5, Definition 2 (strategies with memory, finite-memory and pure strategies), p. 5, the probability measure, pp. 5–6, and the limit-average payoff, the objectives $\mathrm{LimAvg}_{=1}$ and $\mathrm{LimAvg}_{>\lambda_1}$ and almost-sure winning, p. 6. <https://arxiv.org/abs/1308.4846v1>
