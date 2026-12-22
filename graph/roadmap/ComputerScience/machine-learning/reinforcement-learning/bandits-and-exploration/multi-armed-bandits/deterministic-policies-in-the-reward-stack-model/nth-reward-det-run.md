# A deterministic policy reads each arm's stack in order

Let $k$ be a natural number, let
$f = (f_t)_{t \ge 0}$ be a deterministic policy, which plays the arm
$f_t(h) \in \{0, \dots, k - 1\}$ after a history $h$ of $t$ rounds, and let
$x = (x_{s,j})_{s \ge 0,\ 0 \le j \le k - 1}$ be real reward stacks, $x_{s,j}$ being the entry at
position $s$ of the stack of arm $j$. Let $H_n$ be the history of $n$ rounds that $f$ produces
on $x$ (`detRun`): round $t + 1$ plays the arm $a = f_t(H_t)$ and receives the reward
$x_{N_a(H_t), a}$, where $N_a(h)$ is the number of rounds of $h$ in which arm $a$ is played
(`pullCount`). Then for every arm $i$, every $m \ge 0$ and every $n \ge 0$, the reward
$r_m(i, H_n)$ of the $(m + 1)$-th round of $H_n$ in which arm $i$ is played (`nthReward`) is
$x_{m,i}$ if $m < N_i(H_n)$, and $0$ otherwise.

## Sources

- A. Garivier and O. Cappé, *The KL-UCB Algorithm for Bounded Stochastic Bandits and Beyond*, Proceedings of the 24th Annual Conference on Learning Theory, PMLR 19 (2011), 359–376, Section 2, p. 362 (states that the agent, choosing the action $A_t$ from its past observations, gets the reward $X_t = X_{A_t, N_{A_t}(t)}$, where $(X_{a,s})_{s \ge 1}$ are the rewards of action $a$ and $N_a(t)$ is the number of times $a$ is chosen up to time $t$); the source lets the choices use an independent randomization and takes rewards in $[0, 1]$, while here the choices are the deterministic maps $f_t$, the stacks hold any real numbers and positions are counted from $0$, so that $x_{m,i}$ stands for $X_{i, m + 1}$. The publisher's copy, the version read: <https://proceedings.mlr.press/v19/garivier11a/garivier11a.pdf>
