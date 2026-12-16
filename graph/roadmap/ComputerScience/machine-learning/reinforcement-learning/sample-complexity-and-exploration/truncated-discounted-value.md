# T-step discounted return of a policy in a Markov decision process

Let $M$ be a
stochastic Markov decision process with finitely many states and actions, rewards $r(s, a)$ and
transition probabilities $P(s, a, s')$, let $\pi$ be a history-dependent randomized policy, $s_0$
a state, $\gamma$ a real number and $T$ a natural number. The $T$-step discounted return of $\pi$
from $s_0$ is the expectation, over the histories $(s_0, a_0, s_1, \dots, a_{T-1}, s_T)$ of $T$
transitions drawn from the trajectory law of $\pi$ started at $s_0$, which gives a history from
$s_0$ the product of the policy's action probabilities and the transition probabilities along it,
of the discounted return $\sum_{k=0}^{T-1} \gamma^k r(s_k, a_k)$ of their first $T$ steps, the
empty sum $0$ when $T = 0$.

## Sources

- M. Kearns and S. Singh, "Near-Optimal Reinforcement Learning in Polynomial Time", *Machine Learning* 49 (2002), 209–232, Definitions 3 and 4, equations (4) and (6), where payoffs are attached to states and policies are stationary and deterministic.
