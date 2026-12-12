# One phase of successive elimination

For estimates $q_t(i) \in \mathbb{R}$ and radii
$r_t \in \mathbb{R}$ ($t \in \mathbb{N}$, $i \in \{0, \dots, k - 1\}$), and every
$t \in \mathbb{N}$, the set $S_{t+1}$ of arms surviving $t + 1$ phases is the set of arms
$i \in S_t$ with $q_{t+1}(j) - q_{t+1}(i) < 2 r_{t+1}$ for every $j \in S_t$.

## Sources

- E. Even-Dar, S. Mannor and Y. Mansour, *Action Elimination and Stopping Conditions for the Multi-Armed Bandit and Reinforcement Learning Problems*, J. Mach. Learn. Res. 7 (2006), 1079–1105, <https://www.jmlr.org/papers/volume7/evendar06a/evendar06a.pdf>, Algorithm 3 (p. 1086), for its empirical means and radii $\alpha_t$; here for arbitrary real $q_t(i)$ and $r_t$.
