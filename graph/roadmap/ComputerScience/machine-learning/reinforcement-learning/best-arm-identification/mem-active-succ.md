# Membership after one more phase

For estimates $q_t(i) \in \mathbb{R}$ and radii
$r_t \in \mathbb{R}$ ($t \in \mathbb{N}$, $i \in \{0, \dots, k - 1\}$), every $t \in \mathbb{N}$
and every arm $i$: $i \in S_{t+1}$ if and only if $i \in S_t$ and
$q_{t+1}(j) - q_{t+1}(i) < 2 r_{t+1}$ for every $j \in S_t$, where $S_t$ is the set of arms
surviving $t$ phases of successive elimination.

## Sources

- E. Even-Dar, S. Mannor and Y. Mansour, *Action Elimination and Stopping Conditions for the Multi-Armed Bandit and Reinforcement Learning Problems*, JMLR 7 (2006), 1079–1105, §3.1, Algorithm 3, p. 1086. The condition is the retention rule, here stated for arbitrary real estimates and radii. <https://www.jmlr.org/papers/volume7/evendar06a/evendar06a.pdf>
