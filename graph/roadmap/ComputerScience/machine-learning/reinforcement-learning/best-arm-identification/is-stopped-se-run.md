# Stopping of successive elimination on reward stacks

Let $k \ge 1$, let
$(r_s)_{s \ge 1}$ be real radii, let $x = (x_{m,i})$ be real reward stacks, $x_{m,i}$ being the
reward of the $(m + 1)$-th sample of arm $i \in \{0, \dots, k - 1\}$, and let $S_s$ be the sets of
arms in play of successive elimination on the means $\bar x_i(s) = \frac{1}{s} \sum_{m < s} x_{m,i}$
of the stacks: $S_0 = \{0, \dots, k - 1\}$, and $S_{s+1}$ is the set of the arms $i \in S_s$ with
$\bar x_j(s + 1) - \bar x_i(s + 1) < 2 r_{s+1}$ for every $j \in S_s$. Let $c \ge 0$ with
$|S_c| \le 1$, let $N_c = \sum_{u < c,\ |S_u| \ge 2} |S_u|$, and let $n \ge N_c$. Then on the
stacks $x$, after the first $n$ rounds of successive elimination with radii $r$ (`seArm`), the
algorithm has stopped, at most one arm being in play in the phase of round $n + 1$; the number of
samples drawn in the phases with at least two arms in play before that phase is $N_c$; and if an
arm $a$ is in $S_c$, the arm played in round $n + 1$ is $a$.

In Lean, arms and rounds are counted from `0`: $N_c$ is `samplesThrough`, the history of the first
$n$ rounds is `seRun r x n`, the stop is `IsStopped`, the number of samples is `seSamples`, and
the arm played in round $n + 1$ is `seArm r (seRun r x n)`.

## Sources

- E. Even-Dar, S. Mannor and Y. Mansour, *Action Elimination and Stopping Conditions for the Multi-Armed Bandit and Reinforcement Learning Problems*, J. Mach. Learn. Res. 7 (2006), 1079–1105, Section 3.1, Algorithm 3, p. 1086 (stops when one arm is left and outputs it); the source does not state the rounds after the stop: the replay of the last arm is introduced here. Copy read: the publisher's PDF, <https://www.jmlr.org/papers/volume7/evendar06a/evendar06a.pdf>.
