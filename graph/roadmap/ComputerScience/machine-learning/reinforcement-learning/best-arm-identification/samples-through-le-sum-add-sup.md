# Sample count of successive elimination

For each $t \in \mathbb{N}$ and each arm
$i \in \{0, \dots, k - 1\}$ let $q_t(i), r_t \in \mathbb{R}$, and let $S_t$ be the surviving sets
of successive elimination: $S_0$ is the set of all arms and $S_{t+1}$ is the set of $i \in S_t$
with $q_{t+1}(j) - q_{t+1}(i) < 2 r_{t+1}$ for every $j \in S_t$. Let $\mu_i \in \mathbb{R}$ for
each arm $i$, let $b$ be an arm with $\mu_j \le \mu_b$ for every arm $j$, and assume
$|q_s(j) - \mu_j| < r_s$ for every $s \ge 1$ and every arm $j$. Let $c_i \in \mathbb{N}$ for each
arm $i$ (the value $c_b$ is not used) with $c_i \ge 1$ and $4 r_{c_i} \le \mu_b - \mu_i$ for every
arm $i \ne b$, and let $C$ be the largest $c_i$ over the arms $i \ne b$, with $C = 0$ when $b$ is
the only arm. Then for every $T \in \mathbb{N}$ the number of samples drawn in the first $T$
phases, $\sum_{t < T,\ |S_t| \ge 2} |S_t|$, is at most $\sum_{i \ne b} c_i + C$.

## Sources

- E. Even-Dar, S. Mannor and Y. Mansour, *Action Elimination and Stopping Conditions for the Multi-Armed Bandit and Reinforcement Learning Problems*, J. Mach. Learn. Res. 7 (2006), 1079–1105, <https://www.jmlr.org/papers/volume7/evendar06a/evendar06a.pdf>, Section 3.1, proof of Theorem 8 (p. 1087). The source states for Algorithm 3 (p. 1086), for arms indexed so that $p_1 > p_2 > \dots > p_n$ (Section 2.1, p. 1082), on the event that every estimate is within $\alpha_t$ of its mean, that the number of arm samples is $2 t_2 + \sum_{i=3}^{n} t_i$, where $t_i$ is the time by which the non-best arm $a_i$ is eliminated. Here the conclusion is the upper bound $\sum_{i \ne b} c_i + C$, for strict bands holding for every arm, any arm $b$ of largest mean and given times $c_i$.
