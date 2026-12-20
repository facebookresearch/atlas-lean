# Samples of a suboptimal arm under successive elimination

For each $t \in \mathbb{N}$ and
each arm $i \in \{0, \dots, k - 1\}$ let $q_t(i), r_t \in \mathbb{R}$, and let $S_t$ be the
surviving sets of successive elimination: $S_0$ is the set of all arms and $S_{t+1}$ is the set of
$i \in S_t$ with $q_{t+1}(j) - q_{t+1}(i) < 2 r_{t+1}$ for every $j \in S_t$. Let
$\mu_i \in \mathbb{R}$ for each arm $i$, let $b$ be an arm with $\mu_j \le \mu_b$ for every arm
$j$, and assume $|q_s(j) - \mu_j| < r_s$ for every $s \ge 1$ and every arm $j$. If an arm $i$ and
a natural number $c \ge 1$ satisfy $4 r_c \le \mu_b - \mu_i$, then for every $T \in \mathbb{N}$ the
number of $t < T$ with $|S_t| \ge 2$ and $i \in S_t$, the number of samples of $i$ drawn in the
first $T$ phases, is at most $c$.

## Sources

- E. Even-Dar, S. Mannor and Y. Mansour, *Action Elimination and Stopping Conditions for the Multi-Armed Bandit and Reinforcement Learning Problems*, J. Mach. Learn. Res. 7 (2006), 1079–1105, <https://www.jmlr.org/papers/volume7/evendar06a/evendar06a.pdf>, Section 3.1, proof of Theorem 8 (p. 1087). The source states it for Algorithm 3 (p. 1086), for a unique arm $a_1$ of largest mean, with $\Delta_i = p_1 - p_i > 0$ for $i = 2, \dots, n$, on the event that every estimate is within $\alpha_t$ of its mean: a non-best arm $a_i$ is eliminated once a time $t_i$ with $\Delta_i - 2 \alpha_{t_i} \ge 2 \alpha_{t_i}$ is reached, and its count of arm samples takes $t_i$ samples of $a_i$. Here the bands are strict and hold for every arm, $b$ is any arm of largest mean, and the time $c$ is any time with $4 r_c \le \mu_b - \mu_i$, the source's condition on $t_i$.
