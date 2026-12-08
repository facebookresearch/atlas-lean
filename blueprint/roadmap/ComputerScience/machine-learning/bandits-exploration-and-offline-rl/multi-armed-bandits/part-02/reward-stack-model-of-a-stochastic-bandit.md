# Reward-stack model of a stochastic bandit

Let $\nu = (P_1, \dots, P_k)$ be a stochastic bandit and $\pi = (\pi_t)$ a policy, and fix a horizon $n$. In the
reward-stack model, every arm $i$ has an infinite stack of rewards $X_{1,i}, X_{2,i}, \dots$, and the stacks
$(X_{s,i})_{s \ge 1,\, 1 \le i \le k}$ are drawn from the product law $\bigotimes_{s \ge 1} \bigotimes_{i=1}^k P_i$.
The rounds are then played in turn: at round $t$, the arm $A_t$ is drawn from
$\pi_t(\cdot \mid A_1, X_1, \dots, A_{t-1}, X_{t-1})$, which reads the history and not the stacks, and the reward is
$X_t = X_{T_{A_t}(t),\,A_t}$, the next unused entry of the chosen arm's stack, where $T_i(t)$ is the number of rounds
among $1, \dots, t$ in which arm $i$ is chosen. The model is the joint law of the stacks and of the history
$(A_1, X_1, \dots, A_n, X_n)$; for $n = 0$ it is the law of the stacks with the empty history.

The source uses stacks of $n$ entries and arms that are measurable functions of the history; here the stacks are
infinite, so that the same stacks serve every horizon, and the arms are drawn from the policy's kernels. In the formal
statement, positions, arms and rounds are counted from $0$: the entry $X_{s,i}$ is stored at position $s - 1$ of the
stack of the arm stored as $i - 1$, the coordinate $t$ of a history holds round $t + 1$, and the kernel indexed by $t$
is $\pi_{t+1}$.

## Related topics

- [Equality in law of the reward-stack and canonical bandit models](../part-01/equality-in-law-of-the-reward-stack-and-canonical-bandit-models.md): the law of the interaction $(A_1, X_1, \dots, A_n, X_n)$ in the reward-stack model is the canonical law.

## Sources

- T. Lattimore and Cs. Szepesvári, *Bandit Algorithms*, Cambridge University Press, 2020 (author copy), §4.6 (the reward-stack model) and Exercise 4.4. <https://tor-lattimore.com/downloads/book/book.pdf>
