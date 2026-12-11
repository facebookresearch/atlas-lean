# Successive elimination removes an arm whose gap is at least four radii

For each
$t \in \mathbb{N}$ and each arm $i \in \{0, \dots, k - 1\}$ let $q_t(i), r_t \in \mathbb{R}$, and
let $S_t$ be the surviving sets of successive elimination: $S_0$ is the set of all arms and
$S_{t+1}$ is the set of $i \in S_t$ with $q_{t+1}(j) - q_{t+1}(i) < 2 r_{t+1}$ for every
$j \in S_t$. Let $\mu_i \in \mathbb{R}$ for each arm $i$, let $b$ be an arm with $\mu_j \le \mu_b$
for every arm $j$, and assume $|q_s(j) - \mu_j| < r_s$ for every $s \ge 1$ and every arm $j$. Then
every arm $i$ and every $t \ge 1$ with $4 r_t \le \mu_b - \mu_i$ satisfy $i \notin S_t$.

## Sources

- E. Even-Dar, S. Mannor and Y. Mansour, *Action Elimination and Stopping Conditions for the Multi-Armed Bandit and Reinforcement Learning Problems*, J. Mach. Learn. Res. 7 (2006), 1079–1105, <https://www.jmlr.org/papers/volume7/evendar06a/evendar06a.pdf>, Section 3.1, proof of Theorem 8 (p. 1087). The source states it for Algorithm 3 (p. 1086), for a unique arm $a_1$ of largest mean, with $\Delta_i = p_1 - p_i > 0$ for $i = 2, \dots, n$, on the event that every estimate is within $\alpha_t$ of its mean: a non-best arm $a_i$ is eliminated once a time $t_i$ with $\Delta_i - 2 \alpha_{t_i} \ge 2 \alpha_{t_i}$, that is $4 \alpha_{t_i} \le \Delta_i$, is reached. Here the bands are strict and hold for every arm, and $b$ is any arm of largest mean.
