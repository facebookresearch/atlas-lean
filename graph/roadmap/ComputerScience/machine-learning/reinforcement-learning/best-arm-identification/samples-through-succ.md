# The sample count after one more phase

For estimates $q_t(i) \in \mathbb{R}$ and radii
$r_t \in \mathbb{R}$ ($t \in \mathbb{N}$, $i \in \{0, \dots, k - 1\}$) and every
$T \in \mathbb{N}$, the number of samples drawn in the first $T + 1$ phases is the number drawn
in the first $T$ phases plus $|S_T|$ when $|S_T| \ge 2$, and plus $0$ otherwise, where $S_T$ is
the set of arms surviving $T$ phases of successive elimination.

## Sources

- E. Even-Dar, S. Mannor and Y. Mansour, *Action Elimination and Stopping Conditions for the Multi-Armed Bandit and Reinforcement Learning Problems*, JMLR 7 (2006), 1079–1105, §3.1, Algorithm 3, p. 1086. The increment counts one sample for each surviving arm of a nonterminal phase and excludes samples after stopping. <https://www.jmlr.org/papers/volume7/evendar06a/evendar06a.pdf>
