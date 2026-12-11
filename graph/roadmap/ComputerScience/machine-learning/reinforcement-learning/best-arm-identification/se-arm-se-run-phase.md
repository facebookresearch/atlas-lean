# Phases of successive elimination on reward stacks

Let $k \ge 1$, let
$(r_s)_{s \ge 1}$ be real radii, let $x = (x_{m,i})$ be real reward stacks, $x_{m,i}$ being the
reward of the $(m + 1)$-th sample of arm $i \in \{0, \dots, k - 1\}$, and let $S_s$ be the sets of
arms in play of successive elimination on the means $\bar x_i(s) = \frac{1}{s} \sum_{m < s} x_{m,i}$
of the stacks: $S_0 = \{0, \dots, k - 1\}$, and $S_{s+1}$ is the set of the arms $i \in S_s$ with
$\bar x_j(s + 1) - \bar x_i(s + 1) < 2 r_{s+1}$ for every $j \in S_s$. Let $s \ge 0$ be such that
$|S_u| \ge 2$ for every $u < s$, let $N_s = \sum_{u < s,\ |S_u| \ge 2} |S_u|$, and suppose
$|S_s| \ge 2$. Then for every $j < |S_s|$, on the stacks $x$, successive elimination with radii
$r$ (`seArm`) plays in round $N_s + j + 1$ the $(j + 1)$-th smallest arm of $S_s$.

In Lean, arms and rounds are counted from `0`: $N_s$ is `samplesThrough`, the round $N_s + j + 1$
is chosen after `seRun r x (N_s + j)`, and the arm is the entry `j` of `(S_s).sort`.

## Sources

- E. Even-Dar, S. Mannor and Y. Mansour, *Action Elimination and Stopping Conditions for the Multi-Armed Bandit and Reinforcement Learning Problems*, J. Mach. Learn. Res. 7 (2006), 1079–1105, Section 3.1, Algorithm 3, p. 1086 (samples every arm still in play once in each pass of its loop); the source does not state the order of the samples, which is introduced here. Copy read: the publisher's PDF, <https://www.jmlr.org/papers/volume7/evendar06a/evendar06a.pdf>.
