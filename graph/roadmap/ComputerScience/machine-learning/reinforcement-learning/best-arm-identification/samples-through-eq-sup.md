# The sample count stops growing at the largest cutoff

For each $t \in \mathbb{N}$ and each
arm $i \in \{0, \dots, k - 1\}$ let $q_t(i), r_t \in \mathbb{R}$, and let $S_t$ be the surviving
sets of successive elimination. Let $\mu_i \in \mathbb{R}$ for each arm $i$, let $b$ be an arm
with $\mu_j \le \mu_b$ for every arm $j$, and assume $|q_s(j) - \mu_j| < r_s$ for every $s \ge 1$
and every arm $j$. Let $c_i \in \mathbb{N}$ for each arm $i$ (the value $c_b$ is not used) with
$c_i \ge 1$ and $4 r_{c_i} \le \mu_b - \mu_i$ for every arm $i \ne b$, and let $C$ be the largest
$c_i$ over the arms $i \ne b$, with $C = 0$ when $b$ is the only arm. Then for every $T \ge C$ the
number of samples drawn in the first $T$ phases equals the number drawn in the first $C$ phases.

## Sources

- E. Even-Dar, S. Mannor and Y. Mansour, *Action Elimination and Stopping Conditions for the Multi-Armed Bandit and Reinforcement Learning Problems*, J. Mach. Learn. Res. 7 (2006), 1079–1105, <https://www.jmlr.org/papers/volume7/evendar06a/evendar06a.pdf>, Algorithm 3 (p. 1086), which stops once one arm remains, and the proof of Theorem 8 (p. 1087), for a unique arm of largest mean and the event that every estimate is within $\alpha_t$ of its mean. Here the bands are strict and hold for every arm, and the times $c_i$ are given.
