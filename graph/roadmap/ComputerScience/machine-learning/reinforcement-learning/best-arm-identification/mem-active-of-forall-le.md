# Successive elimination keeps an arm of largest mean

For each $t \in \mathbb{N}$ and each
arm $i \in \{0, \dots, k - 1\}$ let $q_t(i), r_t \in \mathbb{R}$, and let $S_t$ be the surviving
sets of successive elimination: $S_0$ is the set of all arms and $S_{t+1}$ is the set of
$i \in S_t$ with $q_{t+1}(j) - q_{t+1}(i) < 2 r_{t+1}$ for every $j \in S_t$. Let
$\mu_i \in \mathbb{R}$ for each arm $i$, and let $b$ be an arm with $\mu_j \le \mu_b$ for every
arm $j$. If $|q_t(i) - \mu_i| < r_t$ for every $t \ge 1$ and every arm $i$, then $b \in S_t$ for
every $t \in \mathbb{N}$.

## Sources

- E. Even-Dar, S. Mannor and Y. Mansour, *Action Elimination and Stopping Conditions for the Multi-Armed Bandit and Reinforcement Learning Problems*, J. Mach. Learn. Res. 7 (2006), 1079–1105, <https://www.jmlr.org/papers/volume7/evendar06a/evendar06a.pdf>, Section 3.1, proof of Theorem 8 (p. 1087). The source states it for Algorithm 3 (p. 1086), for a unique arm $a_1$ of largest mean, with $\Delta_i = p_1 - p_i > 0$ for $i = 2, \dots, n$ (Theorem 8, pp. 1086–1087), on the event that $|\hat p^t_a - p_a| \le \alpha_t$ for every time $t$ and every surviving arm $a$. Here the bands are strict, $|q_t(i) - \mu_i| < r_t$, and hold for every arm; any arm of largest mean may be taken, ties allowed.
