# Samples of one arm drawn by successive elimination in its first phases

For each
$t \in \mathbb{N}$ and each arm $i \in \{0, \dots, k - 1\}$ let $q_t(i), r_t \in \mathbb{R}$, and
let $S_t$ be the surviving sets of successive elimination: $S_0$ is the set of all arms and
$S_{t+1}$ is the set of $i \in S_t$ with $q_{t+1}(j) - q_{t+1}(i) < 2 r_{t+1}$ for every
$j \in S_t$. For $T \in \mathbb{N}$ and an arm $i$, the number of samples of $i$ drawn in the first
$T$ phases is the number of $t < T$ with $|S_t| \ge 2$ and $i \in S_t$.

## Sources

- E. Even-Dar, S. Mannor and Y. Mansour, *Action Elimination and Stopping Conditions for the Multi-Armed Bandit and Reinforcement Learning Problems*, J. Mach. Learn. Res. 7 (2006), 1079–1105, <https://www.jmlr.org/papers/volume7/evendar06a/evendar06a.pdf>, Algorithm 3 (p. 1086), in which each phase samples every surviving arm once and which stops once one arm remains.
