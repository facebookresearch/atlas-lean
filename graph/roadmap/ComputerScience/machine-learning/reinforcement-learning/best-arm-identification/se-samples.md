# Samples drawn by successive elimination

Let $k \ge 1$, let $(r_s)_{s \ge 1}$ be real
radii, let $h$ be a history of $t$ rounds of a $k$-armed bandit, with arms in
$\{0, \dots, k - 1\}$, let $\hat\mu_i(s)$ be the mean of the first $s$ rewards of arm $i$ in $h$,
a missing reward counting as $0$, and let $S_0 = \{0, \dots, k - 1\}$ and $S_{u+1}$ be the set of
the arms $i \in S_u$ with $\hat\mu_j(u + 1) - \hat\mu_i(u + 1) < 2 r_{u+1}$ for every
$j \in S_u$. Schedule the rounds $1, 2, \dots$ in phases $u = 0, 1, \dots$: a phase $u$ with
$|S_u| \ge 2$ has $|S_u|$ rounds and is followed by phase $u + 1$, and a phase $u$ with
$|S_u| \le 1$ never ends. The value is $\sum_{u < s,\ |S_u| \ge 2} |S_u|$, where $s$ is the phase
of round $t + 1$ in this schedule: the number of samples of the phases before phase $s$ that have
at least two arms in play.

In Lean, $\hat\mu_i(u)$ is `histMean h u i`, $s$ is `sePhase r h`, and the value is
`samplesThrough (histMean h) r (sePhase r h)`.

## Sources

- E. Even-Dar, S. Mannor and Y. Mansour, *Action Elimination and Stopping Conditions for the Multi-Armed Bandit and Reinforcement Learning Problems*, J. Mach. Learn. Res. 7 (2006), 1079–1105, Section 2.1, Definition 1, p. 1082 (the sample complexity bounds the number of time steps until the algorithm terminates), Section 3.1, Algorithm 3, p. 1086 (samples every arm in play once in each pass of its loop), and the proof of Theorem 8, p. 1087 (counts the samples of the arms until they are eliminated); the source does not state a count for the rounds of a phase with at most one arm in play: counting no sample there is introduced here. Copy read: the publisher's PDF, <https://www.jmlr.org/papers/volume7/evendar06a/evendar06a.pdf>.
