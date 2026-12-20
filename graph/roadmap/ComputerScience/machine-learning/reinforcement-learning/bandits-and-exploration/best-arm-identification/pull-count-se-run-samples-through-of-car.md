# Pull counts of successive elimination at the stop

Let $k \ge 1$, let $(r_s)_{s \ge 1}$
be real radii, let $x = (x_{m,i})$ be real reward stacks, $x_{m,i}$ being the reward of the
$(m + 1)$-th sample of arm $i \in \{0, \dots, k - 1\}$, and let $S_s$ be the sets of arms in play
of successive elimination on the means $\bar x_i(s) = \frac{1}{s} \sum_{m < s} x_{m,i}$ of the
stacks: $S_0 = \{0, \dots, k - 1\}$, and $S_{s+1}$ is the set of the arms $i \in S_s$ with
$\bar x_j(s + 1) - \bar x_i(s + 1) < 2 r_{s+1}$ for every $j \in S_s$. Let $c \ge 0$ with
$|S_c| \le 1$ and let $N_c = \sum_{u < c,\ |S_u| \ge 2} |S_u|$. Then on the stacks $x$, in the
first $N_c$ rounds of successive elimination with radii $r$ (`seArm`), each arm $i$ is played as
many times as there are phases $u < c$ with $|S_u| \ge 2$ and $i \in S_u$.

In Lean, arms and rounds are counted from `0`, $N_c$ is `samplesThrough`, the history of the first
$N_c$ rounds is `seRun r x N_c`, the count is `pullCount` and the number of phases is
`armSamplesThrough`.

## Sources

- E. Even-Dar, S. Mannor and Y. Mansour, *Action Elimination and Stopping Conditions for the Multi-Armed Bandit and Reinforcement Learning Problems*, J. Mach. Learn. Res. 7 (2006), 1079–1105, Section 3.1, Algorithm 3, p. 1086 (samples every arm in play once in each pass of its loop and stops when one arm is left), and the proof of Theorem 8, p. 1087 (counts the samples of each arm until it is eliminated); the source does not state this count for the run round by round, which is proved here. Copy read: the publisher's PDF, <https://www.jmlr.org/papers/volume7/evendar06a/evendar06a.pdf>.
