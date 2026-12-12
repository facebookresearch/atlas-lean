# The sample count is monotone in the number of phases

For estimates
$q_t(i) \in \mathbb{R}$ and radii $r_t \in \mathbb{R}$ ($t \in \mathbb{N}$,
$i \in \{0, \dots, k - 1\}$), the number of samples that successive elimination draws in its
first $T$ phases is monotone in $T \in \mathbb{N}$.

## Sources

- E. Even-Dar, S. Mannor and Y. Mansour, *Action Elimination and Stopping Conditions for the Multi-Armed Bandit and Reinforcement Learning Problems*, JMLR 7 (2006), 1079–1105, §3.1, Algorithm 3, p. 1086. The source samples each surviving arm in each nonterminal phase; the monotonicity statement concerns the cumulative number of such draws. <https://www.jmlr.org/papers/volume7/evendar06a/evendar06a.pdf>
