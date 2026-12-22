# Rewards read off a history after one more round

Let $k$ and $t$ be natural numbers, let
$h$ be a history of $t$ rounds of a $k$-armed bandit, and let $h'$ be the history of $t + 1$
rounds that continues $h$ with a round in which arm $a$ is played and the reward
$y \in \mathbb{R}$ is received. For an arm $i$ and $m \ge 0$, let $r_m(i, g)$ be the reward of
the $(m + 1)$-th round of a history $g$ in which arm $i$ is played, and $0$ if there is none
(`nthReward`), and let $N_i(h)$ be the number of rounds of $h$ in which arm $i$ is played
(`pullCount`). Then

$$r_m(i, h') = r_m(i, h) + \mathbf{1}[a = i \text{ and } N_i(h) = m] \, y,$$

where $\mathbf{1}[P]$ is $1$ if $P$ holds and $0$ otherwise.

## Sources

- A. Garivier and O. Cappé, *The KL-UCB Algorithm for Bounded Stochastic Bandits and Beyond*, Proceedings of the 24th Annual Conference on Learning Theory, PMLR 19 (2011), 359–376, §2, p. 362. The source indexes rewards by the number of pulls of their arm. The identity here concerns appending one observation to a finite history, with a missing reward read as zero. <https://proceedings.mlr.press/v19/garivier11a/garivier11a.pdf>
