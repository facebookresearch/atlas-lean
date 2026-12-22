# Mean of a stack entry

Let $\nu = (P_0, \dots, P_{k-1})$ be a stochastic $k$-armed
bandit, with reward laws $P_j$ on $\mathbb{R}$, and let $\mu_i = \int y \, dP_i(y)$ be the mean
of arm $i$ (`StochasticBandit.mean`), a Bochner integral, so that $\mu_i = 0$ when $P_i$ has no
finite first moment. Under the law $\bigotimes_{s \ge 0} \bigotimes_{j=0}^{k-1} P_j$ of the
reward stacks $x = (x_{s,j})_{s \ge 0,\ 0 \le j \le k - 1}$, for every position $s \ge 0$ and
every arm $i$, the Bochner integral of the entry $x_{s,i}$ is $\mu_i$.

## Sources

- A. Garivier and O. Cappé, *The KL-UCB Algorithm for Bounded Stochastic Bandits and Beyond*, Proceedings of the 24th Annual Conference on Learning Theory, PMLR 19 (2011), 359–376, Section 2, p. 362 (states that the rewards $(X_{a,t})_{t \ge 1}$ of each action $a$ have the common expectation $\mu_a$); the source takes rewards in $[0, 1]$, while here the reward laws $P_j$ are any probability measures on $\mathbb{R}$, both sides being $0$ when $P_i$ has no finite first moment. The publisher's copy, the version read: <https://proceedings.mlr.press/v19/garivier11a/garivier11a.pdf>
