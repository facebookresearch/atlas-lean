# The sample count is the sum of the per-arm counts

For estimates
$q_t(i) \in \mathbb{R}$ and radii $r_t \in \mathbb{R}$ ($t \in \mathbb{N}$,
$i \in \{0, \dots, k - 1\}$) and every $T \in \mathbb{N}$, the number
$\sum_{t < T,\ |S_t| \ge 2} |S_t|$ of samples that successive elimination draws in its first $T$
phases equals $\sum_i N_T(i)$, where $N_T(i)$ is the number of $t < T$ with $|S_t| \ge 2$ and
$i \in S_t$, and $S_t$ is the set of arms surviving $t$ phases.

## Sources

- E. Even-Dar, S. Mannor and Y. Mansour, *Action Elimination and Stopping Conditions for the Multi-Armed Bandit and Reinforcement Learning Problems*, JMLR 7 (2006), 1079–1105, §3.1, Algorithm 3, p. 1086. The source samples each surviving arm once per nonterminal phase; the identity here counts those samples by arm at a given phase horizon. <https://www.jmlr.org/papers/volume7/evendar06a/evendar06a.pdf>
