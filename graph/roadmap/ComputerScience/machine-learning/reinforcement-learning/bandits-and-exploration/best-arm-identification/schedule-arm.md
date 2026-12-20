# Arm of a round in the schedule of successive elimination

Let $k \ge 1$ and let
$(A_s)_{s \ge 0}$ be sets of arms in $\{0, \dots, k - 1\}$. Group the rounds $0, 1, 2, \dots$
into consecutive phases, starting with phase $0$: a phase $s$ with $|A_s| \ge 2$ consists of
$|A_s|$ consecutive rounds, of indices $0, \dots, |A_s| - 1$ in the phase, and is followed by
phase $s + 1$; a phase $s$ with $|A_s| \le 1$ never ends, and all its rounds have index $0$. The
arm of a round of index $j$ in phase $s$ is the $(j + 1)$-th smallest arm of $A_s$, or arm $0$ if
$A_s$ has at most $j$ arms.

In Lean, the arm of round `t` is the entry `j` of `(A s).sort`, with default `0`, where
`(s, j) = schedulePos A t`.

## Sources

- E. Even-Dar, S. Mannor and Y. Mansour, *Action Elimination and Stopping Conditions for the Multi-Armed Bandit and Reinforcement Learning Problems*, J. Mach. Learn. Res. 7 (2006), 1079–1105, Section 3.1, Algorithm 3, p. 1086 (samples every arm still in play once in each pass of its loop, and stops when one arm is left); the source does not state an order of the samples within a pass or what is played after the stop: the increasing order, and the replay of the arm left after the stop, are introduced here. Copy read: the publisher's PDF, <https://www.jmlr.org/papers/volume7/evendar06a/evendar06a.pdf>.
