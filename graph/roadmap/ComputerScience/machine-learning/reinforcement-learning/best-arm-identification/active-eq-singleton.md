# Successive elimination ends with the best arm

For each $t \in \mathbb{N}$ and each arm
$i \in \{0, \dots, k - 1\}$ let $q_t(i), r_t \in \mathbb{R}$, and let $S_t$ be the surviving sets
of successive elimination: $S_0$ is the set of all arms and $S_{t+1}$ is the set of $i \in S_t$
with $q_{t+1}(j) - q_{t+1}(i) < 2 r_{t+1}$ for every $j \in S_t$. Let $\mu_i \in \mathbb{R}$ for
each arm $i$, let $b$ be an arm with $\mu_j \le \mu_b$ for every arm $j$, and assume
$|q_s(j) - \mu_j| < r_s$ for every $s \ge 1$ and every arm $j$. Let $c_i \in \mathbb{N}$ for each
arm $i$ (the value $c_b$ is not used) with $c_i \ge 1$ and $4 r_{c_i} \le \mu_b - \mu_i$ for every
arm $i \ne b$, and let $C$ be the largest $c_i$ over the arms $i \ne b$, with $C = 0$ when $b$ is
the only arm. Then $S_t = \{b\}$ for every $t \ge C$.

## Sources

- E. Even-Dar, S. Mannor and Y. Mansour, *Action Elimination and Stopping Conditions for the Multi-Armed Bandit and Reinforcement Learning Problems*, J. Mach. Learn. Res. 7 (2006), 1079–1105, <https://www.jmlr.org/papers/volume7/evendar06a/evendar06a.pdf>, Section 3.1, proof of Theorem 8 (p. 1087). The source states for Algorithm 3 (p. 1086), for a unique arm of largest mean, on the event that every estimate is within $\alpha_t$ of its mean, that the best arm is never eliminated and that every non-best arm eventually is. Here the bands are strict and hold for every arm, and the times $c_i$, with $4 r_{c_i} \le \mu_b - \mu_i$ as for the source's elimination times $t_i$, are given.
