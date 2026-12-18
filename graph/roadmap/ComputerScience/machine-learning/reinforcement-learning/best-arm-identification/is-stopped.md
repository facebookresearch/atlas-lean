# Successive elimination has stopped

Let $k \ge 1$, let $(r_s)_{s \ge 1}$ be real radii,
let $h$ be a history of $t$ rounds of a $k$-armed bandit, with arms in $\{0, \dots, k - 1\}$, let
$\hat\mu_i(s)$ be the mean of the first $s$ rewards of arm $i$ in $h$, a missing reward counting
as $0$, and let $S_0 = \{0, \dots, k - 1\}$ and $S_{s+1}$ be the set of the arms $i \in S_s$ with
$\hat\mu_j(s + 1) - \hat\mu_i(s + 1) < 2 r_{s+1}$ for every $j \in S_s$. Schedule the rounds
$1, 2, \dots$ in phases $s = 0, 1, \dots$: a phase $s$ with $|S_s| \ge 2$ has $|S_s|$ rounds and
is followed by phase $s + 1$, and a phase $s$ with $|S_s| \le 1$ never ends. Successive
elimination with radii $r$ has stopped after $h$ when $|S_s| \le 1$, where $s$ is the phase of
round $t + 1$ in this schedule.

In Lean, $\hat\mu_i(s)$ is `histMean h s i`, $s$ is `sePhase r h`, and the condition is
`(active (histMean h) r (sePhase r h)).card ≤ 1`.

## Sources

- E. Even-Dar, S. Mannor and Y. Mansour, *Action Elimination and Stopping Conditions for the Multi-Armed Bandit and Reinforcement Learning Problems*, J. Mach. Learn. Res. 7 (2006), 1079–1105, Section 3.1, Algorithm 3, p. 1086 (stops when one arm is left); the source does not state a stop when no arm is left, which needs a radius $r_s \le 0$ and is introduced here. Copy read: the publisher's PDF, <https://www.jmlr.org/papers/volume7/evendar06a/evendar06a.pdf>.
