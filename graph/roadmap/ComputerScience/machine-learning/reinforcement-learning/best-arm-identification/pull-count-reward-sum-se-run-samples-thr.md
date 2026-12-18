# Successive elimination on reward stacks at the start of a phase

Let $k \ge 1$, let
$(r_s)_{s \ge 1}$ be real radii, let $x = (x_{m,i})$ be real reward stacks, $x_{m,i}$ being the
reward of the $(m + 1)$-th sample of arm $i \in \{0, \dots, k - 1\}$, and let $S_s$ be the sets of
arms in play of successive elimination on the means $\bar x_i(s) = \frac{1}{s} \sum_{m < s} x_{m,i}$
of the stacks: $S_0 = \{0, \dots, k - 1\}$, and $S_{s+1}$ is the set of the arms $i \in S_s$ with
$\bar x_j(s + 1) - \bar x_i(s + 1) < 2 r_{s+1}$ for every $j \in S_s$. Let $s \ge 0$ be such that
$|S_u| \ge 2$ for every $u < s$, let $N_s = \sum_{u < s,\ |S_u| \ge 2} |S_u|$, and let $i$ be an
arm with $i \in S_u$ for every $u < s$. Then on the stacks $x$, in the first $N_s$ rounds of
successive elimination with radii $r$ (`seArm`), arm $i$ is played $s$ times, and the sum of the
rewards of these plays is $\sum_{m < s} x_{m,i}$.

In Lean, arms and rounds are counted from `0`, $N_s$ is `samplesThrough`, the history of the first
$N_s$ rounds is `seRun r x N_s`, the count is `pullCount` and the sum of the rewards is
`UCB.rewardSum`.

## Sources

- E. Even-Dar, S. Mannor and Y. Mansour, *Action Elimination and Stopping Conditions for the Multi-Armed Bandit and Reinforcement Learning Problems*, J. Mach. Learn. Res. 7 (2006), 1079–1105, Section 3.1, Algorithm 3, p. 1086 (its empirical mean $\hat p^t_a$ of an arm $a$ in play is the average reward of $a$ by time $t$, after $t$ samples of $a$); the source does not state this count for the run round by round, which is proved here. Copy read: the publisher's PDF, <https://www.jmlr.org/papers/volume7/evendar06a/evendar06a.pdf>.
