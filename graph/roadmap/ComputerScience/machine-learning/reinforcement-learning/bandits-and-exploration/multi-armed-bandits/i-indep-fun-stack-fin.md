# Independence of the first entries of a stack

Let $\nu = (P_0, \dots, P_{k-1})$ be a
stochastic $k$-armed bandit, with reward laws $P_j$ on $\mathbb{R}$. Under the law
$\bigotimes_{s \ge 0} \bigotimes_{j=0}^{k-1} P_j$ of the reward stacks
$x = (x_{s,j})_{s \ge 0,\ 0 \le j \le k - 1}$, for every $s \ge 0$ and every arm $i$, the first
$s$ entries $x_{0,i}, \dots, x_{s-1,i}$ of the stack of arm $i$ are mutually independent; for
$s = 0$ the family is empty.

## Sources

- A. Garivier and O. Cappé, *The KL-UCB Algorithm for Bounded Stochastic Bandits and Beyond*, Proceedings of the 24th Annual Conference on Learning Theory, PMLR 19 (2011), 359–376, Section 2, p. 362 (states that, for each action $a$, the rewards $(X_{a,t})_{t \ge 1}$ are independent); the source states it for the whole sequence of rewards in $[0, 1]$, while here it is stated for the first $s$ entries of the stack of arm $i$, and the reward laws $P_j$ are any probability measures on $\mathbb{R}$. The publisher's copy, the version read: <https://proceedings.mlr.press/v19/garivier11a/garivier11a.pdf>
