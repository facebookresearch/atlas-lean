# When successive elimination on reward stacks has stopped

Let $k \ge 1$, let
$(r_s)_{s \ge 1}$ be real radii, let $x = (x_{m,i})$ be real reward stacks, $x_{m,i}$ being the
reward of the $(m + 1)$-th sample of arm $i \in \{0, \dots, k - 1\}$, and let $S_s$ be the sets of
arms in play of successive elimination on the means $\bar x_i(s) = \frac{1}{s} \sum_{m < s} x_{m,i}$
of the stacks: $S_0 = \{0, \dots, k - 1\}$, and $S_{s+1}$ is the set of the arms $i \in S_s$ with
$\bar x_j(s + 1) - \bar x_i(s + 1) < 2 r_{s+1}$ for every $j \in S_s$. For every $n \ge 0$, on the
stacks $x$, successive elimination with radii $r$ (`seArm`) has stopped after its first $n$
rounds, at most one arm being in play in the phase of round $n + 1$, if and only if there is a
$c \ge 0$ with $|S_c| \le 1$ and $\sum_{u < c,\ |S_u| \ge 2} |S_u| \le n$.

In Lean, arms and rounds are counted from `0`: the history of the first $n$ rounds is
`seRun r x n`, the stop is `IsStopped`, and the sum is `samplesThrough`.

## Sources

- E. Even-Dar, S. Mannor and Y. Mansour, *Action Elimination and Stopping Conditions for the Multi-Armed Bandit and Reinforcement Learning Problems*, J. Mach. Learn. Res. 7 (2006), 1079–1105, Section 3.1, Algorithm 3, p. 1086 (samples every arm in play once in each pass of its loop and stops when one arm is left); the source does not state this criterion, which is proved here. Copy read: the publisher's PDF, <https://www.jmlr.org/papers/volume7/evendar06a/evendar06a.pdf>.
