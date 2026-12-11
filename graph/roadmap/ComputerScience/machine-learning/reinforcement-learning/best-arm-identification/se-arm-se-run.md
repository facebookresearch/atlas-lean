# Successive elimination on reward stacks

Let $k \ge 1$, let $(r_s)_{s \ge 1}$ be real
radii and let $x = (x_{m,i})$ be real reward stacks, $x_{m,i}$ being the reward of the
$(m + 1)$-th sample of arm $i \in \{0, \dots, k - 1\}$. Let
$\bar x_i(s) = \frac{1}{s} \sum_{m < s} x_{m,i}$ for $s \ge 1$, let $S_0 = \{0, \dots, k - 1\}$
and let $S_{s+1}$ be the set of the arms $i \in S_s$ with
$\bar x_j(s + 1) - \bar x_i(s + 1) < 2 r_{s+1}$ for every $j \in S_s$. On the stacks $x$, in which
the reward of each round is the first entry of the chosen arm's stack not received in an earlier
round, successive elimination with radii $r$ (`seArm`) plays in every round $n + 1$, $n \ge 0$,
the arm that the schedule of the sets $S_s$ plays in round $n + 1$: while $|S_s| \ge 2$, phase
$s$ has $|S_s|$ rounds, which play the arms of $S_s$ once each in increasing order, and the first
phase $s$ with $|S_s| \le 1$ never ends, all its rounds playing the arm of $S_s$, or arm $0$ if
$S_s$ is empty.

In Lean, arms and rounds are counted from `0`: `seRun r x n` is the history of the first $n$
rounds on the stacks `x`, $\bar x_i(s)$ is `UCB.empMean (fun m ↦ x m i) s`, the sets $S_s$ are
`active (fun s i ↦ UCB.empMean (fun m ↦ x m i) s) r`, and the schedule is `scheduleArm`.

## Sources

- E. Even-Dar, S. Mannor and Y. Mansour, *Action Elimination and Stopping Conditions for the Multi-Armed Bandit and Reinforcement Learning Problems*, J. Mach. Learn. Res. 7 (2006), 1079–1105, Section 3.1, Algorithm 3, p. 1086 (states the passes of the algorithm in terms of the empirical means $\hat p^t_a$ after $t$ samples of each arm still in play); the source does not state the order of the samples within a pass or the rounds after the stop, which are introduced here. Copy read: the publisher's PDF, <https://www.jmlr.org/papers/volume7/evendar06a/evendar06a.pdf>.
