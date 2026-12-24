# One step of Howard's policy iteration contracts the value error

Consider a finite discounted Markov decision process with at least one state, nonempty
state-dependent action sets, stochastic transitions, real transition rewards and $0<\gamma<1$.
Let $\pi_k$ and $\pi_{k+1}$ be consecutive policies in Howard's policy iteration from any
initial deterministic stationary policy. For the exact value $V^{\pi_k}$, switch simultaneously
in every state where the incumbent does not maximize the action value over the admissible
actions. Choose any maximizer there and retain every other incumbent, even on ties. Stop
without an update if there is no switch. Write $V^*$ for the optimal value and $V^\pi$ for
the value of a policy $\pi$. With $\|u\|_\infty=\max_i |u(i)|$ over the states $i$,

$$
\|V^*-V^{\pi_{k+1}}\|_\infty \le \gamma\,\|V^*-V^{\pi_k}\|_\infty.
$$

Results stated with one action set at every state apply through the reduction on [Switching rules for discounted policy iteration](discounted-policy-switches.md).

## Depends on

- [Switching rules for discounted policy iteration](discounted-policy-switches.md)
- [Markov decision process](../../value-iteration/mdp.md)
- [Stochastic Markov decision process](../../value-iteration/stochastic.md)
- [Q-value of an action](../../value-iteration/q-value.md)
- [Value of a policy](../../value-iteration/policy-value.md)
- [Optimal value of a discounted Markov decision process](../../value-iteration/optimal-value.md)

## Proof depends on

- [Policy improvement theorem](../../policy-iteration/policy-value-le-policy-value-improve.md)
- [A policy's value satisfies its Bellman equation](../../value-iteration/policy-bellman-policy-value.md)
- [A greedy policy's Bellman update is the optimal update](../../value-iteration/policy-bellman-greedy.md)
- [No deterministic policy beats the optimal value](../../value-iteration/policy-value-le-optimal-value.md)

## Sources

- B. Scherrer, [*Improved and Generalized Upper Bounds on the Complexity of Policy Iteration*](https://arxiv.org/pdf/1306.0386v4), arXiv:1306.0386v4 (2016), §1, pp. 1–2 for the setup and Lemma 1, §2, Lemma 2 and footnote 3 for the inequality, §5 for its proof. The maximizations are over the actions admissible at each state. The arXiv listing names Mathematics of Operations Research (INFORMS, 2016) as the paper's venue (arXiv:1306.0386v4, listing read 20 December 2026).
