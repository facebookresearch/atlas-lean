# Equality in law of the reward-stack and canonical bandit models

Let $\nu = (P_1, \dots, P_k)$ be a stochastic bandit with $k$ arms and reward distributions on $\mathbb{R}$, let
$\pi = (\pi_t)$ be a policy, given by probability kernels from the histories of the earlier rounds to the arms, and fix a
horizon $n \ge 0$. In the reward-stack model, each arm $i$ has a stack $(X_{s,i})_{s \ge 1}$ of rewards, the stacks being
drawn before the first round from the product law $\bigotimes_{s \ge 1} \bigotimes_{i=1}^k P_i$; at round $t$ the arm
$A_t$ is drawn from $\pi_t(\cdot \mid A_1, X_1, \dots, A_{t-1}, X_{t-1})$, and the reward $X_t$ is the next unused entry of
the stack of $A_t$. Then the history $(A_1, X_1, \dots, A_n, X_n)$ of the reward-stack model has the canonical law
$\mathbb{P}_{\nu\pi}$.

The statement holds for every policy. The source's policies, whose arms are measurable functions of the history, are the
special case of kernels that are point masses at measurable functions of the history.

## Sources

- T. Lattimore and Cs. Szepesvári, *Bandit Algorithms*, Cambridge University Press, 2020 (author copy), Section 4.6: conditions (a) and (b) on the interaction, Proposition 4.8 (any two probability spaces satisfying them give the same law of the history) and the reward-stack model; Exercise 4.4 (the random-table and stacked-reward models satisfy condition (b)), which with Proposition 4.8 gives the equality of the laws. <https://tor-lattimore.com/downloads/book/book.pdf>
