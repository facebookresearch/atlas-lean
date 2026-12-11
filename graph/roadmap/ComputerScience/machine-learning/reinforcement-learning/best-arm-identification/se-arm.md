# Arm chosen by successive elimination

Let $k \ge 1$ and let $(r_s)_{s \ge 1}$ be real
numbers, the radii. Consider a history of $t$ rounds of a $k$-armed bandit, with arms
$0, \dots, k - 1$. For each arm $i$ and each $s \ge 1$, let $\hat\mu_i(s)$ be the mean of the
rewards of the first $s$ rounds of the history in which arm $i$ is played, a missing reward
counting as $0$. Let $S_0 = \{0, \dots, k - 1\}$ and, for $s \ge 0$, let $S_{s+1}$ be the set of
the arms $i \in S_s$ with $\hat\mu_j(s + 1) - \hat\mu_i(s + 1) < 2 r_{s+1}$ for every
$j \in S_s$. Schedule the rounds $1, 2, \dots$ in phases $s = 0, 1, \dots$: while
$|S_s| \ge 2$, phase $s$ has $|S_s|$ rounds, which play the arms of $S_s$ once each in increasing
order; the first phase $s$ with $|S_s| \le 1$ never ends, and all its rounds play the arm of
$S_s$, or arm $0$ if $S_s$ is empty. The arm chosen after the history is the arm this schedule
plays in round $t + 1$.

In Lean, arms are `Fin k` and rounds are counted from `0`: applied to a history of $t$ rounds,
`seArm r h` chooses the arm of round $t + 1$, $\hat\mu_i(s)$ is `histMean h s i`, $S_s$ is
`active (histMean h) r s`, and the arm is `scheduleArm (active (histMean h) r) t`.

## Sources

- E. Even-Dar, S. Mannor and Y. Mansour, *Action Elimination and Stopping Conditions for the Multi-Armed Bandit and Reinforcement Learning Problems*, J. Mach. Learn. Res. 7 (2006), 1079–1105, Section 2.1, p. 1082 (an algorithm chooses the arm of time step $t$ from the actions and rewards up to time $t - 1$) and Section 3.1, Algorithm 3, p. 1086 (states the algorithm for the radii $\alpha_t = \sqrt{\ln(c n t^2 / \delta) / t}$, for $n$ arms, a constant $c$ and $\delta > 0$, sampling every arm still in play once in each pass of its loop, removing an arm $a$ when $\hat p^t_{\max} - \hat p^t_a \ge 2 \alpha_t$, and stopping when one arm is left); the source does not state the order of the samples within a pass or what is played after it stops: the increasing order and the replay of the last arm are introduced here. Copy read: the publisher's PDF, <https://www.jmlr.org/papers/volume7/evendar06a/evendar06a.pdf>.
