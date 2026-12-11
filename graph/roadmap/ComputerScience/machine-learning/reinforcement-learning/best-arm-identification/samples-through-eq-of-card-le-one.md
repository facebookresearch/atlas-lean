# No samples once at most one arm survives

For estimates $q_t(i) \in \mathbb{R}$ and radii
$r_t \in \mathbb{R}$ ($t \in \mathbb{N}$, $i \in \{0, \dots, k - 1\}$), let $c \in \mathbb{N}$ be
such that at most one arm survives $c$ phases of successive elimination, $|S_c| \le 1$. Then for
every $T \ge c$ the number of samples drawn in the first $T$ phases equals the number drawn in the
first $c$ phases.

## Sources

- E. Even-Dar, S. Mannor and Y. Mansour, *Action Elimination and Stopping Conditions for the Multi-Armed Bandit and Reinforcement Learning Problems*, J. Mach. Learn. Res. 7 (2006), 1079–1105, <https://www.jmlr.org/papers/volume7/evendar06a/evendar06a.pdf>, Algorithm 3 (p. 1086), which stops sampling once one arm remains; here the phases continue to be defined after that and draw no sample.
